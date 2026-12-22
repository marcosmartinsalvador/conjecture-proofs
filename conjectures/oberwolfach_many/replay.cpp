// Optional faster independent replay for orders 101 through 150.
// Input consists of unshifted nights from test_four.py --bases.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>

using Sizes = std::array<int, 4>;

static int byte() {
    int b = std::getchar();
    if (b == EOF) std::abort();
    return b;
}

static void check(int n, const Sizes &target) {
    constexpr int limit = 150;
    if (n > limit) std::abort();
    const int m = (n-1)/2;
    bool met[limit][limit] = {};
    int base[limit], shift[limit];
    Sizes sizes;
    for (int i = 0; i < m; ++i) {
        if (i == 0 || (n%4 == 1 && i == m/2)) {
            for (auto &x : sizes) x = byte();
            Sizes sorted = sizes;
            std::sort(sorted.begin(), sorted.end());
            if (sorted != target) std::abort();
            bool seen[limit] = {};
            for (int j = 0; j < n; ++j) {
                int x = byte();
                if (x >= n || seen[x]) std::abort();
                base[j] = x;
                seen[x] = true;
            }
        }
        for (int j = 0; j < n; ++j)
            shift[j] = j < 2*m ? (j/m)*m + (j+i)%m : j;
        int pos = 0;
        for (int size : sizes) {
            int end = pos + size;
            int x = shift[base[end-1]];
            for (; pos < end; ++pos) {
                int y = shift[base[pos]];
                if (x == y || met[x][y]) std::abort();
                met[x][y] = met[y][x] = true;
                x = y;
            }
        }
    }
}

int main() {
    int count = 0;
    for (int n = 101; n <= 150; ++n)
        for (int a = 3; 4*a <= n; ++a)
            for (int b = a; 3*b+a <= n; ++b)
                for (int c = b; 2*c+a+b <= n; ++c) {
                    check(n, {a, b, c, n-a-b-c});
                    ++count;
                }
    if (std::getchar() != EOF || std::ferror(stdin)) std::abort();
    std::printf("%d schedules replayed\n", count);
}
