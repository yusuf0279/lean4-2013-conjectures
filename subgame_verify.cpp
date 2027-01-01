#include <bits/stdc++.h>
using namespace std;
static inline int period_formula(int m, int dlt) {
    int d = dlt % (2*m);
    if (d <= m) return 3*m + 2*dlt - d;
    return m * (m + 2*dlt + d) / std::gcd(m, d);
}
int main(int argc, char** argv) {
    int M = argc > 1 ? atoi(argv[1]) : 120;
    int D = argc > 2 ? atoi(argv[2]) : 240;
    auto t0 = chrono::steady_clock::now();
    long long pairs = 0, failPer = 0, failDual = 0, maxN = 0;
    for (int m = 1; m <= M; m++) {
        for (int dlt = 1; dlt <= D; dlt++) {
            int p = period_formula(m, dlt);
            int S[3] = {m, m + dlt, 2*m + dlt};
            int maxS = S[2];
            int N = p + maxS + 2;
            if ((long long)N > 30000000LL) continue; // safety
            maxN = max(maxN, (long long)N);
            vector<unsigned char> vw(N + 1, 0), vs(N + 1, 0);
            for (int x = 1; x <= N; x++) {
                bool seen[4] = {false,false,false,false};
                for (int k = 0; k < 3; k++) { int s = S[k]; if (s <= x) { int v = vw[x-s]; if (v < 4) seen[v] = true; } }
                int mex = 0; while (mex < 4 && seen[mex]) mex++;
                vw[x] = (unsigned char)mex;
                bool seen2[4] = {false,false,false,false};
                for (int k = 0; k < 3; k++) { int y = x - S[k]; int v = (y >= 0) ? vs[y] : 0; if (v < 4) seen2[v] = true; }
                int mex2 = 0; while (mex2 < 4 && seen2[mex2]) mex2++;
                vs[x] = (unsigned char)mex2;
            }
            bool okP = true;
            // sufficient base: x in [0, maxS-1] (for wall: for x>=maxS all moves allowed and induction gives periodicity)
            for (int x = 0; x < maxS && x + p <= N; x++) if (vw[x+p] != vw[x]) { okP = false; break; }
            // also check a much wider window for safety
            if (okP) for (int x = 0; x + p <= N; x++) if (vw[x+p] != vw[x]) { okP = false; break; }
            static const int sigma[4] = {2,1,0,3};
            bool okD = true;
            for (int x = 0; x <= p + maxS && x <= N; x++) {
                int idx = p - ((m + dlt + x) % p);
                int val = (idx >= 0 && idx <= N) ? vs[idx] : 0;
                if (vw[x] != sigma[val]) { okD = false; break; }
            }
            pairs++;
            if (!okP) { failPer++; if (failPer <= 10) printf("PERIOD FAIL m=%d dlt=%d p=%d\n", m, dlt, p); }
            if (!okD) { failDual++; if (failDual <= 10) printf("DUAL FAIL m=%d dlt=%d p=%d\n", m, dlt, p); }
        }
    }
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("M=%d D=%d pairs=%lld failPeriod=%lld failDual=%lld maxN=%lld time=%.1fs\n", M, D, pairs, failPer, failDual, maxN, secs);
    return 0;
}
