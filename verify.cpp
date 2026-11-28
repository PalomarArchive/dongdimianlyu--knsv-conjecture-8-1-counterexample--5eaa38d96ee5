// c++ -std=c++17 -O2 verify.cpp -o /tmp/verify-knsv && /tmp/verify-knsv
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using Slot = array<int, 6>;

int parity(const Slot& p) {
    int inversions = 0;
    for (int j = 0; j < 6; ++j)
        for (int i = 0; i < j; ++i)
            inversions += p[i] > p[j];
    return inversions % 2;
}

int main() {
    // Bits 0,1,2 stand for vertices a,b,c within a slot.
    const Slot incidence{0, 1, 2, 3, 4, 7};
    array<vector<unsigned>, 2> hub_neighbors;
    Slot p{0, 1, 2, 3, 4, 5};
    do {
        unsigned neighbors = 0;
        for (int i = 0; i < 6; ++i)
            neighbors |= unsigned(incidence[p[i]]) << (3*i);
        assert(__builtin_popcount(neighbors) == 8);
        hub_neighbors[parity(p)].push_back(neighbors);
    } while (next_permutation(p.begin(), p.end()));

    // Each entry lists the two endpoints of an internal edge as a bitmask.
    const array<vector<unsigned>, 6> decoration{
        vector<unsigned>{}, {3}, {5}, {6}, {3,5}, {3,5,6}
    };
    vector<unsigned> edges;
    for (int i = 0; i < 6; ++i)
        for (unsigned mask : decoration[i])
            edges.push_back(mask << (3*i));

    for (int prime : {7, 1000003}) {
        array<int,19> two{}, three{}, four{};
        two[0] = three[0] = four[0] = 1;
        for (int j = 1; j <= 18; ++j) {
            two[j] = 2*two[j-1] % prime;
            three[j] = 3*three[j-1] % prime;
            four[j] = 4*four[j-1] % prime;
        }
        array<int,9> hub{};
        for (int k = 0; k <= 8; ++k)
            hub[k] = (4*two[k] + 3*three[8-k]) % prime;
        array<long long,2> sums{};
        for (unsigned red = 0; red < (1u<<18); ++red) {
            int nred = __builtin_popcount(red);
            long long base = 1LL*four[nred]*three[18-nred] % prime;
            for (unsigned edge : edges) {
                if ((red & edge) == edge) base = base*2 % prime;
                if ((red & edge) == 0) base = base*3 % prime;
            }
            for (int side = 0; side < 2; ++side) {
                long long weight = base;
                for (unsigned neighbors : hub_neighbors[side])
                    weight = weight*hub[__builtin_popcount(red & neighbors)] % prime;
                sums[side] = (sums[side]+weight) % prime;
            }
        }
        cout << "mod " << prime << ", scaled loopy values " << sums[0]
             << " and " << sums[1] << ", difference "
             << (sums[0]-sums[1]+prime)%prime << '\n';
        assert((sums[0]-sums[1]+prime)%prime == (prime == 7 ? 4 : 39074));
    }
}
