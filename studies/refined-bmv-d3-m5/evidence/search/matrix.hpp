#pragma once

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <stdexcept>
#include <limits>

constexpr int max_d = 6;
constexpr int max_m = 6;
constexpr int max_n = 7;
using Complex = std::complex<double>;

template<class R> struct Matrix {
    using C = std::complex<R>;
    std::array<C, max_d * max_d> entries{};
    int d = 0;
    Matrix() = default;
    explicit Matrix(int dim) : d(dim) {}
    C& operator()(int i, int j) { return entries[i * d + j]; }
    C operator()(int i, int j) const { return entries[i * d + j]; }
};
using Mat = Matrix<double>;

template<class R> Matrix<R> identity(int d) {
    Matrix<R> a(d);
    for (int i = 0; i < d; ++i) a(i,i) = 1;
    return a;
}

template<class R> Matrix<R> operator*(const Matrix<R>& a, const Matrix<R>& b) {
    Matrix<R> c(a.d);
    for (int i = 0; i < a.d; ++i)
        for (int k = 0; k < a.d; ++k)
            for (int j = 0; j < a.d; ++j)
                c(i,j) += a(i,k) * b(k,j);
    return c;
}

template<class R> Matrix<R> adjoint(const Matrix<R>& a) {
    Matrix<R> result(a.d);
    for (int i = 0; i < a.d; ++i)
        for (int j = 0; j < a.d; ++j) result(i,j) = std::conj(a(j,i));
    return result;
}

template<class R> R trace(const Matrix<R>& a) {
    R result = 0;
    for (int i = 0; i < a.d; ++i) result += a(i,i).real();
    return result;
}

template<class R> std::array<Matrix<R>, max_m + 1> coefficients(
    int length, int m, const std::array<R, max_d>& a, const Matrix<R>& b) {
    std::array<Matrix<R>, max_m + 1> f, next;
    for (auto& matrix : f) matrix = Matrix<R>(b.d);
    f[0] = identity<R>(b.d);
    for (int p = 1; p <= length; ++p) {
        for (int k = 0; k <= std::min(m, p); ++k) {
            next[k] = k == 0 ? Matrix<R>(b.d) : b * f[k-1];
            for (int i = 0; i < b.d; ++i)
                for (int j = 0; j < b.d; ++j) next[k](i,j) += a[i] * f[k](i,j);
        }
        std::swap(f, next);
    }
    return f;
}

inline int choose(int n, int k) {
    if (k < 0 || k > n) return 0;
    int result = 1;
    for (int j = 1; j <= k; ++j) result = result * (n - j + 1) / j;
    return result;
}

template<class R> R ipow(R x, int exponent) {
    R result = 1;
    for (int k = 0; k < exponent; ++k) result *= x;
    return result;
}

template<class R> struct Eigen {
    std::array<R, max_d> values{};
    Matrix<R> vectors;
};

template<class R> Eigen<R> eigen(Matrix<R> h) {
    using C = std::complex<R>;
    Eigen<R> result{{}, identity<R>(h.d)};
    for (int sweep = 0; sweep < 40; ++sweep) {
        R largest = 0, scale = 0;
        for (int p = 0; p < h.d; ++p) scale = std::max(scale, std::abs(h(p,p)));
        for (int p = 0; p < h.d; ++p)
            for (int q = p+1; q < h.d; ++q) largest = std::max(largest, std::abs(h(p,q)));
        // Small rotations can contribute to an exponential trace with a much smaller scale.
        const R eps = std::numeric_limits<R>::epsilon();
        const R tol = 4 * eps * eps * std::max(scale, largest);
        if (largest <= tol) {
            for (int p = 0; p < h.d; ++p) result.values[p] = h(p,p).real();
            return result;
        }
        for (int p = 0; p < h.d-1; ++p) {
            for (int q = p+1; q < h.d; ++q) {
                R magnitude = std::abs(h(p,q));
                if (magnitude <= tol) continue;
                R delta = (h(q,q).real() - h(p,p).real()) / 2;
                R t = std::copysign(magnitude / (std::abs(delta) + std::hypot(delta, magnitude)), delta);
                R c = 1 / std::sqrt(1 + t*t);
                C s = (c*t/magnitude) * h(p,q);
                for (int k = 0; k < h.d; ++k) {
                    if (k != p && k != q) {
                        C kp = h(k,p), kq = h(k,q);
                        h(k,p) = c*kp - std::conj(s)*kq;
                        h(k,q) = s*kp + c*kq;
                        h(p,k) = std::conj(h(k,p));
                        h(q,k) = std::conj(h(k,q));
                    }
                    C vp = result.vectors(k,p), vq = result.vectors(k,q);
                    result.vectors(k,p) = c*vp - std::conj(s)*vq;
                    result.vectors(k,q) = s*vp + c*vq;
                }
                h(p,p) = h(p,p).real() - t*magnitude;
                h(q,q) = h(q,q).real() + t*magnitude;
                h(p,q) = h(q,p) = 0;
            }
        }
    }
    throw std::runtime_error("Hermitian Jacobi converged too slowly");
}

template<class R> Matrix<R> spectral(const Eigen<R>& eig, const std::array<R, max_d>& diagonal) {
    Matrix<R> result(eig.vectors.d);
    for (int i = 0; i < result.d; ++i) {
        for (int j = i; j < result.d; ++j) {
            for (int k = 0; k < result.d; ++k)
                result(i,j) += eig.vectors(i,k) * diagonal[k] * std::conj(eig.vectors(j,k));
            result(j,i) = std::conj(result(i,j));
        }
        result(i,i) = result(i,i).real();
    }
    return result;
}

template<class R> R eigen_max(const Eigen<R>& e) {
    return *std::max_element(e.values.begin(), e.values.begin()+e.vectors.d);
}
