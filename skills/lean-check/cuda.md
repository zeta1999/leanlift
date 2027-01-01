# CUDA kernels

`lang = "cuda"` compiles the kernel as C++ with `cuda_on_cpu.h` and runs its threads one
after another. That tests the two things that go wrong most without an error: which element
each thread touches, and the whole-number logic around it. Example: `examples/check/cuda-clamp`.

**The program.** Include the real `.cu` file, or the lines cut from it. Make buffers of
exactly the size the real caller makes, so that the strict build stops at a write past the
end. Fill the output with a value the kernel never writes. Then

    cuda_on_cpu::launch(blocks, threads_per_block, [&] { my_kernel(a, b, n); }, backwards);

once forwards and once backwards. If the two outputs differ, two threads write one element:
print `order`. A kernel with `__syncthreads()` needs `launch_with_barriers`, and then runs in
whatever order the machine picks. Ask about one element per input, or print a small array.

**The model.** One thread is a function from its block and thread number to the element it
writes and the value, or nothing. The claims worth having, all proved in `cuda-clamp`:

- one writer: two launched threads that write the same element are the same thread;
- in bounds: nobody writes outside the buffer;
- all written: every element the caller reads was written by someone.

A thread that loops (`for (i = first; i < n; i += stride)`) writes the elements with
`i % stride = first`. Say the three in that form, for any `i`, and the loop needs no induction
beyond "every element it visits has that remainder".

With these three, "what does element i hold" has one answer, and `answer` can say it without
running any thread.

**The same rule on CPU and GPU.** Make each an `[[impl]]` of one model, or a folder each while one of them is still wrong. That is the check
that catches the two drifting apart. Code that only exists inside a kernel's `switch` can be
cut out by a script into a small function. If a case is missing there, leave it missing: start
the result at a value nobody writes, and print `NOT-WRITTEN`.

**Not shown, so put it in `limits`.** Nothing ran on a card. Races between threads that
don't change the answer here, memory order, and atomics are not checked. `nvcc` fuses
multiply and add by default and the math library differs, so float results agree with the
card only up to rounding. Shared memory keeps its values from the block before, which a card
does not promise.

Split into one-thread model, ownership and bounds after KernelProof
(github.com/ahmadmustafaanis/KernelProof), which proves whole kernels equal to a PyTorch
reference. None of its code is used here.
