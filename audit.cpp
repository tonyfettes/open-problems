// Independent count of the finite representatives for density (D-1)/D.
// Intentionally uses the broad z <= 2*b bound and visits every such z.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>

int main(int argc, char** argv) {
    int denominator = 100;
    if (argc == 2) {
        const std::string_view input(argv[1]);
        const auto [end, error] =
            std::from_chars(input.begin(), input.end(), denominator);
        if (error != std::errc{} || end != input.end()) return 2;
    }
    // This bound also keeps all products well inside 64-bit arithmetic.
    if (argc > 2 || denominator < 2 || denominator > 500) return 2;
    using Int = std::int64_t;
    const Int D = denominator;
    Int count = 0, uniform = 0, tightened = 0;
    for (Int b = 3; b < D; ++b) {
        for (Int a = 2; a < b; ++a) {
            if (2*a <= b) continue;
            for (Int x = 1; x < a; ++x) {
                for (Int y = 1; y < b; ++y) {
                    const Int residual = (D-1)*a*b - D*(x*b+y*a);
                    if (residual <= 0) continue;
                    for (Int z = 1; z <= 2*b; ++z) {
                        const Int c = std::max(b+1, (D*a*b*z+residual-1)/residual);
                        if (c >= 2*(x+y)+z) continue;
                        const Int B = b*(a-x)/a;
                        const Int C = c*(a-x)/a;
                        if (B > 0 && C > 0 && y*C+z*B <= B*C) continue;
                        ++count;
                        if (a >= x+y+z-1) ++uniform;
                        else if ((x+y)*c+z*a <= a*c || x*b+(y+z)*a <= a*b)
                            ++tightened;
                    }
                }
            }
        }
    }
    std::cout << "representatives=" << count << " near_uniform=" << uniform
              << " tightened=" << tightened
              << " schedules=" << count-uniform-tightened << '\n';
}
