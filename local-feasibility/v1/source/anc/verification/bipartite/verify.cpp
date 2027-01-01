// Verify the box certificate for connected bipartite graphs with eight edges.
// The driver supplies the conflict masks, then the certificate in graph order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

constexpr int n = 8, all = (1 << n) - 1, cap = 64;
using Tuple = array<int, n>;
using Mask = int;

int graph_id, boxes, words, references, splits, proper, faces, points, eligible, hits, below;
Tuple conflict;
vector<Mask> days, cliques;
set<array<int, 3>> orders;
vector<Tuple> gaps;

void check(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

int read_int(int low, int high) {
    int x;
    check(bool(cin >> x) && low <= x && x <= high, "invalid integer");
    return x;
}

// Compute all first-moved-index comparisons, and the strict comparisons
// from inclusion of open conflict neighbourhoods.
void prepare() {
    days.clear();
    cliques.clear();
    orders.clear();
    gaps.clear();
    for (Mask s = 1; s <= all; ++s) {
        bool maximal_matching = true;
        Mask common = 0;
        for (int i = 0; i < n; ++i) {
            if (bool(s & (1 << i)) != !(s & conflict[i])) maximal_matching = false;
            if (!(s & ~(conflict[i] | (1 << i)))) common |= 1 << i;
        }
        if (maximal_matching) days.push_back(s);
        if (common == s) cliques.push_back(s);
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i != j && !(conflict[i] & ~conflict[j])) orders.insert({i, j, 1});
        }
    }
    Tuple p;
    iota(p.begin(), p.end(), 0);
    while (next_permutation(p.begin(), p.end())) {
        bool preserves = true;
        for (int i = 0; i < n && preserves; ++i) {
            for (int j = 0; j < i; ++j) {
                if (((conflict[i] >> j) & 1) != ((conflict[p[i]] >> p[j]) & 1))
                    preserves = false;
            }
        }
        if (preserves) {
            int i = 0;
            while (p[i] == i) ++i;
            orders.insert({i, p[i], 0});
        }
    }
}

// Subtract exact rates from 5/6. The denominator is at most 6 * 63^8.
// A capped coordinate costs an unspecified positive amount.
bool fits(const Tuple& f, Mask clique, bool strict = false) {
    int64_t num = 5, den = 6;
    for (int i = 0; i < n; ++i) {
        if (!(clique & (1 << i))) continue;
        if (f[i] == cap) strict = true;
        else {
            num = num * f[i] - den;
            den *= f[i];
        }
    }
    return strict ? num > 0 : num >= 0;
}

bool narrow(Tuple& lo, Tuple& hi) {
    bool changed;
    do {
        changed = false;
        for (auto [i, j, delta] : orders) {
            int lower = min(cap, lo[i] + delta);
            int upper = hi[j] == cap ? cap : hi[j] - delta;
            if (lower > hi[j] || upper < lo[i]) return false;
            if (lo[j] < lower) { lo[j] = lower; changed = true; }
            if (hi[i] > upper) { hi[i] = upper; changed = true; }
        }
        for (Mask s : cliques) {
            if (!fits(hi, s)) return false;
            for (int i = 0; i < n; ++i) {
                if (!(s & (1 << i))) continue;
                Tuple trial = hi;
                trial[i] = lo[i];
                while (!fits(trial, s)) ++trial[i];
                if (lo[i] < trial[i]) { lo[i] = trial[i]; changed = true; }
            }
        }
    } while (changed);
    return true;
}

// One byte per edge. Each comparison is componentwise. Since x and y
// have all top bits clear, no byte borrows from its neighbour.
using Ages = uint64_t;
constexpr Ages one = 0x0101010101010101ULL;
constexpr Ages high = 0x8080808080808080ULL;

bool at_most(Ages x, Ages y) {
    return (((y | high) - x) & high) == high;
}

// Minimal trailing absence vectors on one half. Both halves start at
// their outer boundary. For the right half this reverses the order.
struct Half {
    vector<Ages> states{0};
    vector<pair<Mask, Ages>> actions;
    Ages limit = 0;

    Half(const Tuple& f, Mask active) {
        for (int i = 0; i < n; ++i) {
            if (active & (1 << i)) {
                check(f[i] < cap, "capped deadline treated as exact");
                limit |= Ages(f[i] - 1) << (8 * i);
            }
        }
        for (Mask m : days) {
            Ages keep = 0;
            for (int i = 0; i < n; ++i)
                if (active & ~m & (1 << i)) keep |= Ages(255) << (8 * i);
            actions.emplace_back(m, keep);
        }
    }

    void extend() {
        vector<Ages> next;
        for (Ages u : states) {
            for (auto [m, keep] : actions) {
                Ages v = (u + one) & keep;
                if (!at_most(v, limit)) continue;
                if (any_of(next.begin(), next.end(), [v](Ages w) { return at_most(w, v); }))
                    continue;
                erase_if(next, [v](Ages w) { return at_most(v, w); });
                next.push_back(v);
            }
        }
        states.swap(next);
    }

    bool joins(Ages keep) const {
        // A missing edge has u + 1 + v consecutive absences, at most
        // 62 + 1 + 62 before comparison with its allowed maximum.
        for (Ages u : states)
            for (Ages v : states)
                if (at_most((u + one + v) & keep, limit)) return true;
        return false;
    }

    Mask centres(Mask wanted) const {
        Mask found = 0;
        for (auto [m, keep] : actions)
            if ((m & wanted & ~found) && joins(keep)) found |= m;
        return found & wanted;
    }
};

// Check each point of the face, including every tied maximum. An early
// failure persists at all larger odd lengths by symmetric restriction.
void test_point(const Tuple& f) {
    ++points;
    for (Mask s : cliques) if (!fits(f, s)) return;
    ++eligible;
    int largest = *max_element(f.begin(), f.end());
    Mask active = 0, maxima = 0;
    for (int i = 0; i < n; ++i) {
        if (f[i] < cap) active |= 1 << i;
        if (f[i] == largest) maxima |= 1 << i;
    }
    Half half(f, active);
    if (all_of(cliques.begin(), cliques.end(), [&](Mask s){ return fits(f, s, true); })) {
        ++below;
        for (int r = 1; r <= 7 && !half.states.empty(); ++r) half.extend();
        check(half.states.empty() || !half.centres(maxima), "maximum survives at 15 days");
        return;  // A longer centre would restrict to 15 days.
    }
    for (int r = 1; r <= 51; ++r) {
        half.extend();
        if (half.states.empty()) return;
        if ((has_single_bit(unsigned(r)) || r == 51) && !half.centres(maxima)) return;
    }
    check(largest < cap, "surviving capped point");
    check(half.centres(all) == all, "only some marks survive at 103 days");
    half.extend();
    check(!half.centres(maxima), "maximum survives at 105 days");
    ++hits;
    cout << "E " << graph_id;
    for (int x : f) cout << ' ' << x;
    cout << '\n';
}

// A new word gives its own gap bounds. Later references use these
// bounds in the same graph and edge order.
int digit(char c) {
    if ('0' <= c && c <= '9') return c - '0';
    check('a' <= c && c <= 'f', "invalid day encoding");
    return c - 'a' + 10;
}

Tuple read_word() {
    string s;
    check(bool(cin >> s) && !s.empty() && s.size() % 2 == 0, "invalid word");
    check(s.size() <= 2 * 757, "word exceeds the certificate maximum");
    int period = int(s.size() / 2);
    Tuple first, last, worst{};
    first.fill(-1);
    last.fill(-1);
    for (int t = 0; t < period; ++t) {
        Mask m = 16 * digit(s[2 * t]) + digit(s[2 * t + 1]);
        for (int i = 0; i < n; ++i) {
            if (!(m & (1 << i))) continue;
            check(!(m & conflict[i]), "conflicting day");
            if (first[i] < 0) first[i] = t;
            else worst[i] = max(worst[i], t - last[i]);
            last[i] = t;
        }
    }
    for (int i = 0; i < n; ++i) {
        check(first[i] >= 0, "missing edge");
        worst[i] = max(worst[i], period - last[i] + first[i]);
    }
    return worst;
}

void visit(Tuple lo, Tuple hi) {
    ++boxes;
    if (!narrow(lo, hi)) return;
    char tag;
    check(bool(cin >> tag), "missing box record");

    if (tag == 'W' || tag == 'R') {
        int index;
        if (tag == 'W') {
            ++words;
            gaps.push_back(read_word());
            index = int(gaps.size()) - 1;
        } else {
            ++references;
            index = read_int(1, int(gaps.size())) - 1;
        }
        for (int i = 0; i < n; ++i) check(gaps[index][i] <= lo[i], "cyclic gap too long");
        return;
    }

    if (tag == 'B') {
        ++splits;
        int i = read_int(0, n - 1);
        int cut = read_int(lo[i], hi[i] - 1);
        Tuple right = lo;
        right[i] = cut + 1;
        visit(right, hi);
        hi[i] = cut;
        visit(lo, hi);
        return;
    }

    Mask fixed;
    if (tag == 'P') {
        ++proper;
        int length = read_int(1, 31);
        check(length % 2 == 1, "even block length");
        Mask mark = 1 << read_int(0, n - 1);
        fixed = read_int(1, all);
        check((fixed | mark) != all, "no edge left to delete");
        Half half(lo, fixed);
        for (int r = 0; r < length / 2; ++r) half.extend();
        check(!half.centres(mark), "centre possible after deletion");
    } else {
        check(tag == 'M', "unknown box record");
        ++faces;
        int i = read_int(-1, n - 1);
        fixed = i < 0 ? all : all ^ (1 << i);
        for (int j = 0; j < n; ++j)
            if (fixed & (1 << j)) check(lo[j] < cap, "capped fixed coordinate");
        if (i < 0) test_point(lo);
        else {
            Tuple point = lo;
            for (int t = lo[i]; t <= hi[i]; ++t) {
                point[i] = t;
                test_point(point);
            }
        }
    }

    // The checked face fixes exactly these coordinates at their lower
    // endpoints. All other points have a first increase in this set.
    for (int j = 0; j < n; ++j) {
        if (!(fixed & (1 << j)) || lo[j] == hi[j]) continue;
        Tuple child = lo;
        ++child[j];
        visit(child, hi);
        hi[j] = lo[j];
    }
}

int main() try {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    vector<Tuple> graphs(94);
    for (auto& row : graphs)
        for (int& x : row) x = read_int(0, all);
    for (int i = 0; i < n; ++i)
        check(graphs.front()[i] == (all ^ (1 << i)), "first type is not the star");

    for (graph_id = 2; graph_id <= 94; ++graph_id) {
        char tag;
        check(bool(cin >> tag) && tag == 'G', "missing graph");
        read_int(graph_id, graph_id);
        conflict = graphs[graph_id - 1];
        prepare();
        Tuple lo, hi;
        lo.fill(2);
        hi.fill(cap);
        visit(lo, hi);
    }
    cin >> ws;
    check(cin.eof() && !cin.bad(), "trailing data or read error");
    check(below == 836, "unexpected count below the density bound");
    cout << "Totals " << boxes << ' ' << words << ' ' << references << ' ' << splits
         << ' ' << proper << ' ' << faces << ' ' << points << ' ' << eligible
         << ' ' << hits << '\n';
    return 0;
} catch (const exception& e) {
    cerr << "Graph " << graph_id << ", box " << boxes << ". " << e.what() << '\n';
    return 1;
}
