// Second check of the eight-edge bipartite certificate.
// All local tests run forward from the first day of the block.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

using namespace std;
using List = array<int, 8>;
using Counters = array<unsigned char, 8>;
using Mask = int;

struct State {
    Counters left;  // Days still available, counting the current day.
    Mask due;       // Entries equal to one, cached to skip impossible steps.
};

struct Graph {
    List conflict;
    vector<Mask> maximal;
    vector<Mask> cliques;

    void prepare() {
        // List independent sets in descending order. Discard a set if
        // a previously listed maximal set already contains it.
        for (Mask m = 255; m > 0; --m) {
            bool valid = true, clique = true;
            for (int j = 0; j < 8; ++j) {
                if (!(m & (1 << j))) continue;
                if (conflict[j] & m) valid = false;
                if ((conflict[j] & m) != (m ^ (1 << j))) clique = false;
            }
            if (clique) cliques.push_back(m);
            if (!valid) continue;
            bool contained = false;
            for (Mask larger : maximal)
                if ((m & larger) == m) contained = true;
            if (!contained) maximal.push_back(m);
        }
        assert(!maximal.empty());
    }

    bool fits(const List& f, bool strict = false) const {
        // Numerator and denominator of the sum of the finite reciprocals.
        // The denominator is at most 63^8 and the numerator at most four times that.
        for (Mask m : cliques) {
            long long a = 0, b = 1;
            bool capped = false;
            for (int i = 0; i < 8; ++i) {
                if (!(m & (1 << i))) continue;
                if (f[i] == 64) capped = true;
                else {
                    a = a * f[i] + b;
                    b *= f[i];
                }
            }
            if (6 * a > 5 * b || ((strict || capped) && 6 * a == 5 * b)) return false;
        }
        return true;
    }
};

bool dominates(const Counters& x, const Counters& y) {
    for (int j = 0; j < 8; ++j)
        if (x[j] < y[j]) return false;
    return true;
}

// The mark is a disjunction. At least one edge in marks must be present
// on the middle day. A zero mask asks for a block with no mark.
bool admits(const Graph& graph, const List& f, int n, Mask marks, Mask tracked = 255) {
    assert(n > 0 && (!marks || n % 2));
    State start{};
    for (int i = 0; i < 8; ++i) {
        assert(2 <= f[i] && f[i] <= 64);
        if (f[i] == 64) tracked &= ~(1 << i);
        start.left[i] = f[i];
    }
    vector<State> current{start}, next, same_day;
    for (int day = 0; day < n; ++day) {
        next.clear();
        for (Mask served : graph.maximal) {
            if (marks && day == n / 2 && !(served & marks)) continue;
            Mask absent = tracked & ~served;
            same_day.clear();
            for (const State& old : current) {
                if (old.due & absent) continue;
                State s = start;
                for (int i = 0; i < 8; ++i) {
                    if (!(absent & (1 << i))) continue;
                    s.left[i] = old.left[i] - 1;
                    if (s.left[i] == 1) s.due |= 1 << i;
                }
                // Compare only states reached by this same matching.
                // Keeping additional dominated states is harmless.
                bool skip = false;
                for (const State& other : same_day) {
                    if (dominates(other.left, s.left)) {
                        skip = true;
                        break;
                    }
                }
                if (skip) continue;
                auto obsolete = [&](const State& z) { return dominates(s.left, z.left); };
                same_day.erase(remove_if(same_day.begin(), same_day.end(), obsolete), same_day.end());
                same_day.push_back(s);
            }
            next.insert(next.end(), same_day.begin(), same_day.end());
        }
        if (next.empty()) return false;
        current.swap(next);
    }
    return true;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    ifstream input(argv[1]);
    Graph graphs[95];
    for (int g = 1; g <= 94; ++g) {
        for (int& x : graphs[g].conflict) assert(input >> x);
        graphs[g].prepare();
    }
    input >> ws;
    assert(input.eof() && !input.bad());

    int proper = 0, faces = 0, candidates = 0, eligible = 0, hits = 0, below = 0;
    while ((cin >> ws) && !cin.eof()) {
        int g, i, hi;
        assert(cin >> g >> i >> hi);
        assert(2 <= g && g <= 94);
        const Graph& graph = graphs[g];
        int mark = -1, tracked = -1;
        if (i == 8) assert(cin >> mark >> tracked);
        List f;
        for (int& x : f) assert(cin >> x && 2 <= x && x <= 64);

        // A proper-subset test has tag 8. Its omitted tasks have no deadline.
        if (i == 8) {
            assert(0 <= mark && mark < 8 && 0 < tracked && tracked <= 255);
            assert((tracked | (1 << mark)) != 255);
            assert(!admits(graph, f, hi, 1 << mark, tracked));
            ++proper;
            continue;
        }

        // All points of an M face, including every tied maximum.
        assert(0 <= i && i < 8 && f[i] <= hi && hi <= 64);
        ++faces;
        for (; f[i] <= hi; ++f[i]) {
            ++candidates;
            if (!graph.fits(f)) continue;
            ++eligible;
            int top = *max_element(f.begin(), f.end());
            Mask maxima = 0;
            for (int j = 0; j < 8; ++j)
                if (f[j] == top) maxima |= 1 << j;
            if (graph.fits(f, true)) {
                ++below;
                assert(!admits(graph, f, 15, maxima));
            }
            if (!admits(graph, f, 103, maxima)) continue;

            assert(top < 64);
            for (int j = 0; j < 8; ++j) assert(admits(graph, f, 103, 1 << j));
            assert(!admits(graph, f, 105, maxima));
            assert(admits(graph, f, 123, 0) && !admits(graph, f, 124, 0));
            cout << g;
            for (int x : f) cout << ' ' << x;
            cout << '\n';
            ++hits;
        }
        if (faces % 10000 == 0) cerr << "Checked " << faces << " faces\n";
    }
    assert(cin.eof() && !cin.bad());
    assert(proper == 11834 && faces == 61300 && candidates == 76002);
    assert(eligible == 71731 && hits == 17 && below == 836);
    cerr << "Checked " << proper << " proper subsets and " << faces << " faces\n"
         << "Checked " << eligible << " of " << candidates << " points after load filtering\n";
}
