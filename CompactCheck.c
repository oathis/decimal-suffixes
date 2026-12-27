/*
 * Independent integer check of the finite inequalities for decimal suffixes.
 * Build with cc -O3 -std=c11 CompactCheck.c -o CompactCheck
 * Requires two rows of Q unsigned 64-bit integers and Q bytes of sieve data.
 * The program reads no files and uses no floating-point arithmetic.
 */
#include <stdint.h>
#include <stddef.h>

/* Lean's bundled Windows clang only ships the freestanding C headers.
 * In that environment declare the C runtime functions used here. */
#if defined(_WIN64) && defined(__clang__)
# if !__has_include(<stdio.h>)
#  define MINIMAL_HEADERS
# endif
#endif
#ifdef MINIMAL_HEADERS
# define PRIu64 "llu"
# define PRIu32 "u"
# define EXIT_FAILURE 1
# define EXIT_SUCCESS 0
extern int printf(const char *, ...);
extern int puts(const char *);
extern void *malloc(size_t);
extern void *calloc(size_t, size_t);
extern void free(void *);
extern _Noreturn void exit(int);
#else
# include <inttypes.h>
# include <stdio.h>
# include <stdlib.h>
#endif

enum { Q = 22309287, B = 10000, LO = 45395, HI = 45397, T = 20 };
enum { INV = (7 * Q + 1) / 10, LIM = 100000, WORDS = 2 * T + 2 };
_Static_assert(10 * INV == 7 * Q + 1, "invalid inverse");
_Static_assert(Q <= SIZE_MAX / sizeof(uint64_t), "address space too small");

static void require(int ok, const char *reason) {
    if (!ok) {
        printf("FAIL: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

static uint64_t add(uint64_t a, uint64_t b) {
    require(a <= UINT64_MAX - b, "sum overflow");
    return a + b;
}

static uint64_t mul(uint64_t a, uint64_t b) {
    require(!b || a <= UINT64_MAX / b, "product overflow");
    return a * b;
}

/* A base-B natural number, least significant word first. Division by B^k
 * before converting to uint64_t is just dropping the first k words. */
static void multiply_hi(uint32_t *a) {
    uint64_t carry = 0;
    for (int i = 0; i < WORDS; ++i) {
        uint64_t v = add(mul(a[i], HI), carry);
        a[i] = (uint32_t)(v % B);
        carry = v / B;
    }
    require(carry == 0, "power exceeds limb array");
}

static uint64_t floor_ratio(const uint32_t *a, int k) {
    uint64_t result = 0;
    for (int i = WORDS - 1; i >= k; --i)
        result = add(mul(result, B), a[i]);
    return result;
}

/* Eratosthenes up to 99999. Test each decimal suffix directly, allowing
 * repeated numeric values after removing a leading digit and any zeroes. */
static void check_suffixes(void) {
    static unsigned char composite[LIM];
    uint32_t count[6] = {0};
    uint64_t weight = 0, denominator = 1, numerator = 4;
    composite[0] = composite[1] = 1;
    for (unsigned p = 2; p * p < LIM; ++p)
        if (!composite[p])
            for (unsigned j = p * p; j < LIM; j += p)
                composite[j] = 1;
    for (unsigned x = 1; x < LIM; ++x) {
        unsigned digits = 1;
        int valid = 1;
        for (unsigned mod = 10; mod <= LIM; mod *= 10) {
            if (composite[x % mod]) {
                valid = 0;
                break;
            }
            if (x >= mod) ++digits;
        }
        if (valid) {
            ++count[digits];
            weight = add(weight, x <= 23 ? 6 : 2);
        }
    }
    printf("P(0..5):");
    for (int n = 0; n <= 5; ++n) {
        printf(" %" PRIu32, count[n]);
        if (n >= 2) {
            numerator = mul(numerator, HI);
            denominator = mul(denominator, B);
        }
        require(mul(count[n], denominator) <= numerator, "small count");
    }
    printf("\nFive-place weight: %" PRIu64 "\n", weight);
    require(count[1] == 4 && count[2] == 11 && count[3] == 45 &&
            count[4] == 148 && count[5] == 417 && weight == 1278,
            "unexpected initial data");
    require(mul(weight, denominator) <= numerator, "five-place bound");
    require(24 * B <= 6 * HI, "small-suffix weight bound");
}

static unsigned step(unsigned y) {
    y += INV;
    return y < Q ? y : y - Q;
}

/* For x increasing cyclically, let y = x/10 modulo Q. The ten-term
 * window for x loses F(y) and gains F(y+1) as x advances to x+1,
 * because (x+10)/10 is y+1 modulo Q. This takes two row reads per x. */
static uint64_t advance(const uint64_t *row, uint64_t *out,
                        const unsigned char *blocked) {
    uint64_t start = 0, peak = 0;
    unsigned y = 0;
    for (int d = 0; d < 10; ++d, y = step(y))
        start = add(start, row[y]);
    require(y == 1, "window displacement");
    uint64_t sum = start;
    y = 0;
    for (unsigned x = 0; x < Q; ++x) {
        uint64_t value = blocked[x] ? 0 : sum;
        out[x] = value;
        if (value > peak) peak = value;
        require(sum >= row[y], "window subtraction underflow");
        sum = add(sum - row[y], row[y + 1 == Q ? 0 : y + 1]);
        y = step(y);
    }
    require(sum == start && y == 0, "window failed to close");
    return peak;
}

static void compare(const uint64_t *a, const uint64_t *b,
                    const unsigned char *blocked) {
    uint64_t min_lo = UINT64_MAX, min_hi = UINT64_MAX;
    unsigned x_lo = 0, x_hi = 0;
    for (unsigned x = 0; x < Q; ++x) {
        uint64_t left = mul(a[x], LO), middle = mul(b[x], B), right = mul(a[x], HI);
        if (!(left <= middle && middle <= right)) {
            printf("FAIL at x=%u: %" PRIu64 " <= %" PRIu64 " <= %" PRIu64 "\n",
                    x, left, middle, right);
            exit(EXIT_FAILURE);
        }
        if (blocked[x]) {
            require(a[x] == 0 && b[x] == 0, "nonunit has nonzero count");
            continue;
        }
        require(a[x] > 0, "unit has zero count");
        if (middle - left < min_lo) { min_lo = middle - left; x_lo = x; }
        if (right - middle < min_hi) { min_hi = right - middle; x_hi = x; }
    }
    printf("On units: minimum slack, x, F20(x), F21(x)\n");
    printf("10000 F21 - 45395 F20: %" PRIu64 ", %u, %" PRIu64 ", %" PRIu64 "\n",
           min_lo, x_lo, a[x_lo], b[x_lo]);
    printf("45397 F20 - 10000 F21: %" PRIu64 ", %u, %" PRIu64 ", %" PRIu64 "\n",
           min_hi, x_hi, a[x_hi], b[x_hi]);
    puts("On nonunits: both slacks are zero.");
}

int main(void) {
    static const unsigned primes[] = {3, 7, 11, 13, 17, 19, 23};
    uint32_t power[WORDS] = {2};
    uint64_t modulus = 1, phi = 1, units = 0, peak = 1;
    check_suffixes();
    unsigned char *blocked = calloc(Q, sizeof *blocked);
    uint64_t *row = malloc(Q * sizeof *row), *out = malloc(Q * sizeof *out);
    require(blocked && row && out, "allocation failed");
    for (size_t i = 0; i < sizeof primes / sizeof primes[0]; ++i) {
        unsigned p = primes[i];
        modulus = mul(modulus, p);
        phi = mul(phi, p - 1);
        for (unsigned x = 0; x < Q; x += p) blocked[x] = 1;
    }
    require(modulus == Q, "modulus mismatch");
    for (unsigned x = 0; x < Q; ++x) {
        row[x] = !blocked[x];
        units += row[x];
    }
    require(units == phi, "unit count mismatch");
    printf("Modulus: %d, units: %" PRIu64 "\n", Q, units);
    puts("k max(Fk) floor(2*(45397/10000)^k) slack");
    for (int k = 0; k <= T; ++k) {
        uint64_t limit = floor_ratio(power, k);
        require(peak <= limit, "row maximum above bound");
        printf("%2d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               k, peak, limit, limit - peak);
        peak = advance(row, out, blocked);
        if (k == T) break;
        uint64_t *tmp = row; row = out; out = tmp;
        multiply_hi(power);
    }
    printf("21 %" PRIu64 " (comparison row)\n", peak);
    compare(row, out, blocked);
    free(out);
    free(row);
    free(blocked);
    puts("PASS");
    return EXIT_SUCCESS;
}
