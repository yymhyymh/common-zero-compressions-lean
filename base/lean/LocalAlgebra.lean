import ChartExit

/- The finite, noncommutative core of several intermediate steps.
   A "column" is always an element of the ambient ring.  Its right unit e
   need not be the global 1. No commutativity of entries is assumed. -/
namespace Compression.Book
noncomputable section

variable {M : Type*} [Ring M]

theorem cross_four {d u f v t : M}
    (fd : f*t*d=0) (fu : f*t*u=0) (vd : v*t*d=0) (vu : v*t*u=0) :
    (f+v)*t*(d+u) = 0 := by
  rw [add_mul, add_mul, mul_add, mul_add, fd, fu, vd, vu, zero_add, zero_add]

/-- A rectangular equation is preserved by right coefficients term by term.
    The premise is stronger than a single equation on the sum. -/
theorem lift_coeff {d s v a b : M} (h : d*s*v = 0) :
    d*s*(v*a)*b = 0 := by
  rw [← mul_assoc (d*s), h, zero_mul, zero_mul]

theorem lift_sum {n : ℕ} (d : M) (s v a b : Fin n → M)
    (h : ∀ j, d*s j*v j=0) :
    d*(∑ j, s j*(v j*a j)*b j) = 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← mul_assoc, ← mul_assoc]
  exact lift_coeff (h j)

variable [StarRing M]

theorem columns_cross {m n : ℕ} {t : M} (b : Fin m → M) (a : Fin n → M)
    (h : ∀ i j, star (b i)*t*a j = 0) :
    (∑ i, b i*star (b i))*t*(∑ j, a j*star (a j)) = 0 := by
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = b i * (star (b i)*t*a j) * star (a j) := by simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- The nontrivial implication in recovering the missing diagonal.
    The inverse is taken in eMe. -/
theorem read_corner {c q a v e : M}
    (he : Projection e) (hce : c*e=c) (hinv : star c*q*v=e)
    (hz : star q * (c*a*star c) * q = 0) :
    c*a*star c = 0 := by
  have hleft : c * star v * star q * c = c := by
    calc
      _ = c * star (star c*q*v) := by simp only [star_mul, star_star, mul_assoc]
      _ = c := by rw [hinv,he.sa,hce]
  have hright : star c*q*v*star c = star c := by
    rw [hinv]
    simpa only [star_mul,he.sa] using congrArg star hce
  calc
    _ = (c * star v * star q * c) * a * (star c*q*v*star c) := by rw [hleft,hright]
    _ = c * star v * (star q * (c*a*star c) * q) * v * star c := by simp only [mul_assoc]
    _ = 0 := by rw [hz, mul_zero, zero_mul, zero_mul]

/-- Lower volume, p.60. f and g are the second and third colours.
    Given the compression table and the invertible final coefficient,
    the unread diagonal vanishes even if s is not invertible. -/
theorem restore_diagonal {f g z X p q s c a v e : M}
    (hf : Projection f) (hg : Projection g) (hX : star X = X)
    (hq : (f+g)*q=q) (hXq : X*q=p*s) (hqp : star q*p=0)
    (hp : star p*f*q=0) (hfX : comp f X=comp z X) (hz : z*q=0)
    (hgX : comp g X=c*a*star c) (he : Projection e) (hce : c*e=c)
    (hinv : star c*q*v=e) : comp g X=0 := by
  have aux : star q*f*p = 0 := by
    simpa only [star_mul,star_star,hf.sa,star_zero,mul_assoc] using congrArg star hp
  have t₀ : star q*X*q = 0 := by rw [mul_assoc, hXq, ← mul_assoc, hqp, zero_mul]
  have t₁ : star (f*q)*X*q = 0 := by
    rw [star_mul,hf.sa,mul_assoc (star q*f),hXq,← mul_assoc,aux,zero_mul]
  have t₂ : star q*X*(f*q) = 0 := by
    simpa only [star_mul,star_star,hX,star_zero,mul_assoc] using congrArg star t₁
  have t₃ : star (f*q)*X*(f*q) = 0 := by
    calc
      _ = star q * comp f X * q := by simp only [comp,star_mul,hf.sa,mul_assoc]
      _ = 0 := by rw [hfX]; simp only [comp,mul_assoc,hz,mul_zero]
  have gq : g*q=q-f*q := by
    rw [add_mul] at hq
    exact eq_sub_of_add_eq (by rw [add_comm,hq])
  have t₄ : star q * comp g X * q = 0 := by
    calc
      _ = star (g*q)*X*(g*q) := by simp only [comp,star_mul,hg.sa,mul_assoc]
      _ = 0 := by
        rw [gq,star_sub,sub_mul,sub_mul,mul_sub,mul_sub,t₀,t₁,t₂,t₃,sub_zero,sub_zero]
  rw [hgX] at t₄ ⊢
  exact read_corner he hce hinv t₄

#print axioms restore_diagonal
#print axioms columns_cross

end
end Compression.Book
