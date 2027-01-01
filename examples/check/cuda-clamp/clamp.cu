// out[i] = min(x[i] + bias, top), one thread for each element.
__global__ void clamp_add(const int* __restrict__ x, int* __restrict__ out, int n, int bias, int top) {
    const int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const int v = x[i] + bias;
    out[i] = v < top ? v : top;
}
