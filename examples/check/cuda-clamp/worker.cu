// What one element holds after the launch. Input line: n, threads per block, element, bias, top
// The answer is the element's value, `untouched`, or `order` if it depends on thread order.
// The buffers are exactly n long, so the strict build stops at a write past their end.
#include "clamp.cu"
int main() {
    int n, block, at, bias, top;
    while (std::scanf("%d %d %d %d %d", &n, &block, &at, &bias, &top) == 5) {
        const int UNTOUCHED = -2000000000;
        std::vector<int> x(n);
        for (int i = 0; i < n; ++i) x[i] = 37 * i - 500;
        int seen[2];
        for (int backwards = 0; backwards < 2; ++backwards) {
            std::vector<int> out(n, UNTOUCHED);
            const int blocks = (n + block - 1) / block;
            cuda_on_cpu::launch(blocks, block, [&] { clamp_add(x.data(), out.data(), n, bias, top); }, backwards);
            seen[backwards] = at < n ? out[at] : UNTOUCHED;
        }
        if (seen[0] != seen[1]) std::puts("order");
        else if (seen[0] == UNTOUCHED) std::puts("untouched");
        else std::printf("%d\n", seen[0]);
    }
}
