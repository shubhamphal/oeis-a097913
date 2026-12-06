module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

namespace OeisA097913

/-- A positive-definite symmetric integral `n × n` matrix of determinant `1`, representing a
positive-definite unimodular lattice of rank `n`. -/
def IsUnimodularGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ G.det = 1

/-- A positive-definite unimodular Gram matrix with at least one vector of odd norm (strictly odd
Type I lattice). -/
def IsStrictlyOddUnimodularGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsUnimodularGram G ∧ ∃ v : Fin n → ℤ, ¬ Even (dotProduct v (G.mulVec v))

/-- The genus 2 representation count of `[[a, b], [b, c]]` by the integral Gram matrix `G`. -/
noncomputable def genus2RepCount {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (a b c : ℤ) : ℕ :=
  Nat.card {p : (Fin n → ℤ) × (Fin n → ℤ) // dotProduct p.1 (G.mulVec p.1) = a ∧
    dotProduct p.1 (G.mulVec p.2) = b ∧ dotProduct p.2 (G.mulVec p.2) = c}

/-- The genus 2 Siegel theta series of `G`, encoded by its rational Fourier coefficients. -/
noncomputable def genus2Theta {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : (ℤ × ℤ × ℤ) → ℚ :=
  fun t => (genus2RepCount G t.1 t.2.1 t.2.2 : ℚ)

/-- The `ℚ`-linear span of genus 2 Siegel theta series of all rank-`n` unimodular lattices. -/
noncomputable def thetaSpace (n : ℕ) : Submodule ℚ ((ℤ × ℤ × ℤ) → ℚ) := Submodule.span ℚ
    {f | ∃ G : Matrix (Fin n) (Fin n) ℤ, IsUnimodularGram G ∧ f = genus2Theta G}

/-- The `ℚ`-linear span of genus 2 Siegel theta series of strictly odd rank-`n` unimodular
lattices. -/
noncomputable def strictlyOddThetaSpace (n : ℕ) : Submodule ℚ ((ℤ × ℤ × ℤ) → ℚ) := Submodule.span ℚ
    {f | ∃ G : Matrix (Fin n) (Fin n) ℤ, IsStrictlyOddUnimodularGram G ∧ f = genus2Theta G}

/-- Discrete Cauchy convolution of positive-semidefinite genus 2 Fourier-coefficient functions,
corresponding to pointwise multiplication of Siegel theta series under orthogonal direct sum. -/
noncomputable def genus2Conv (f g : (ℤ × ℤ × ℤ) → ℚ) : (ℤ × ℤ × ℤ) → ℚ := fun t =>
    if 0 ≤ t.1 ∧ 0 ≤ t.2.2 then
      let M : ℤ := t.1 + t.2.2
      ∑ a₁ ∈ Finset.Icc 0 t.1, ∑ c₁ ∈ Finset.Icc 0 t.2.2, ∑ b₁ ∈ Finset.filter (fun b₁ : ℤ =>
            b₁ ^ 2 ≤ a₁ * c₁ ∧ (t.2.1 - b₁) ^ 2 ≤ (t.1 - a₁) * (t.2.2 - c₁))
          (Finset.Icc (-M) M),
          f (a₁, b₁, c₁) * g (t.1 - a₁, t.2.1 - b₁, t.2.2 - c₁)
    else 0

/-- The OEIS A097913 sequence: coefficient of `X ^ n` in
`(1 + X ^ 18) / ((1 - X) * (1 - X ^ 8) * (1 - X ^ 12) * (1 - X ^ 24))`. -/
def poincareSeq (n : ℕ) : ℕ := (Finset.filter
    (fun t : ℕ × ℕ × ℕ × ℕ => 18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 ≤ n)
    (Finset.range 2 ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card

/-- The strictly odd Type I genus 2 Poincare sequence: `poincareSeq n` minus the coefficient of
`X ^ n` in `1 / ((1 - X ^ 8) * (1 - X ^ 24))`. -/
def strictlyOddPoincareSeq (n : ℕ) : ℕ := poincareSeq n -
    (Finset.filter (fun t : ℕ × ℕ => 8 * t.1 + 24 * t.2 = n)
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card

/-- Gram matrix `(1)` of the standard integer lattice `ℤ` of rank `1`. -/
def gramZ : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1

/-- Gram matrix of the even unimodular root lattice `E_8 = D_8^+` of rank `8`. -/
def gramE8 : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 7 ∧ j.1 = 7 then 2
  else if i.1 = 7 ∨ j.1 = 7 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1

/-- Gram matrix of the strictly odd unimodular lattice `D_12^+` of rank `12`. -/
def gramD12Plus : Matrix (Fin 12) (Fin 12) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 11 ∧ j.1 = 11 then 3
  else if i.1 = 11 ∨ j.1 = 11 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1

/-- Gram matrix of the strictly odd rank-`18` unimodular lattice `(A_17 ⊕ A_1)^+`, sharing its
genus 2 Siegel theta series with the Construction A lattice of the `[18, 9, 4]` code `I_18`. -/
def gramA17A1 : Matrix (Fin 18) (Fin 18) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 3
  else if (i.1 = 0 ∧ (j.1 = 14 ∨ j.1 = 17)) ∨ (j.1 = 0 ∧ (i.1 = 14 ∨ i.1 = 17)) then 1
  else if i.1 = 0 ∨ j.1 = 0 then 0
  else if i = j then 2
  else if (i.1 + 1 = j.1 ∧ j.1 < 17) ∨ (j.1 + 1 = i.1 ∧ i.1 < 17) then -1
  else 0

/-- Gram matrix of the even unimodular Niemeier lattice `D_24^+` of rank `24`. -/
def gramD24Plus : Matrix (Fin 24) (Fin 24) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 23 ∧ j.1 = 23 then 6
  else if i.1 = 23 ∨ j.1 = 23 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1

/-- Exact generating function, odd-even parity equality, and cubic growth of `poincareSeq`. -/
theorem oeis_a097913_poincare_gf : PowerSeries.mk (fun n => (poincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      1 + PowerSeries.X ^ 18 ∧
    (∀ m : ℕ, poincareSeq (2 * m + 1) = poincareSeq (2 * m)) ∧
    Filter.Tendsto (fun n : ℕ => (poincareSeq n : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds (1 / 6912)) := by
  sorry

/-- Verification of unimodularity and parity type of the five generator Gram matrices `gramZ`,
`gramE8`, `gramD12Plus`, `gramA17A1`, and `gramD24Plus`. -/
theorem oeis_a097913_generators_unimodular : IsStrictlyOddUnimodularGram gramZ ∧
    (IsUnimodularGram gramE8 ∧ ¬ IsStrictlyOddUnimodularGram gramE8) ∧
    IsStrictlyOddUnimodularGram gramD12Plus ∧
    IsStrictlyOddUnimodularGram gramA17A1 ∧
    (IsUnimodularGram gramD24Plus ∧ ¬ IsStrictlyOddUnimodularGram gramD24Plus) := by
  sorry

/-- Explicit five-lattice Hironaka basis of `thetaSpace n`: for every `n : ℕ`, the
`poincareSeq n` orthogonal direct sums `fiveLatticeGram n t` of `{ℤ, E_8, D_12^+, (A_17 ⊕ A_1)^+,
D_24^+}` (with at most one copy of `(A_17 ⊕ A_1)^+`) are unimodular and their genus 2 Siegel theta
series form a `ℚ`-basis of `thetaSpace n`. -/
theorem oeis_a097913_five_lattice_basis (n : ℕ) :
    ∃ (idx : Finset (ℕ × ℕ × ℕ × ℕ)) (L : ℕ × ℕ × ℕ × ℕ → Matrix (Fin n) (Fin n) ℤ),
      idx.card = poincareSeq n ∧
      (∀ t ∈ idx, t.1 < 2 ∧ 18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 ≤ n ∧
        IsUnimodularGram (L t)) ∧
      LinearIndependent ℚ (fun t : idx => genus2Theta (L t.1)) ∧
      Submodule.span ℚ (Set.range fun t : idx => genus2Theta (L t.1)) =
        thetaSpace n := by
  sorry

/-- Exact resolution of OEIS A097913: for every rank `n : ℕ`, `thetaSpace n` is finite-dimensional
over `ℚ` with `finrank = poincareSeq n` and `rank = poincareSeq n`, and the Poincare series of
`thetaSpace` is `(1 + X^18) / ((1 - X) * (1 - X^8) * (1 - X^12) * (1 - X^24))`. -/
theorem oeis_a097913 :
    (∀ n : ℕ,
      FiniteDimensional ℚ (thetaSpace n) ∧
      Module.finrank ℚ (thetaSpace n) = poincareSeq n ∧
      Module.rank ℚ (thetaSpace n) = (poincareSeq n : Cardinal)) ∧
    PowerSeries.mk (fun n => (poincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      1 + PowerSeries.X ^ 18 := by
  sorry

/-- Odd-rank factorization: for every `m : ℕ`, multiplication (discrete genus 2 Cauchy convolution)
by the genus 2 theta series of `ℤ` is a `ℚ`-linear isomorphism `thetaSpace (2 * m) ≃ₗ[ℚ]
thetaSpace (2 * m + 1)`, and every odd-rank unimodular lattice is strictly odd so
`strictlyOddThetaSpace (2 * m + 1) = thetaSpace (2 * m + 1)`. -/
theorem oeis_a097913_odd_rank_factorization (m : ℕ) :
    (∃ φ : thetaSpace (2 * m) ≃ₗ[ℚ] thetaSpace (2 * m + 1),
      ∀ f : thetaSpace (2 * m), (φ f).1 = genus2Conv (genus2Theta gramZ) f.1) ∧
    strictlyOddThetaSpace (2 * m + 1) = thetaSpace (2 * m + 1) := by
  sorry

/-- Exact dimension formula and Poincare series for the strictly odd Type I genus 2 theta space
`strictlyOddThetaSpace n`: `finrank = strictlyOddPoincareSeq n` (= `poincareSeq n - (n/24 + 1)`
when `8 ∣ n`, and `poincareSeq n` otherwise), resolving the strictly odd companion of A097913. -/
theorem oeis_a097913_strictly_odd :
    (∀ n : ℕ,
      FiniteDimensional ℚ (strictlyOddThetaSpace n) ∧
      Module.finrank ℚ (strictlyOddThetaSpace n) = strictlyOddPoincareSeq n ∧
      Module.rank ℚ (strictlyOddThetaSpace n) = (strictlyOddPoincareSeq n : Cardinal) ∧
      strictlyOddPoincareSeq n = poincareSeq n - (if 8 ∣ n then n / 24 + 1 else 0)) ∧
    PowerSeries.mk (fun n => (strictlyOddPoincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      PowerSeries.X + PowerSeries.X ^ 12 - PowerSeries.X ^ 13 + PowerSeries.X ^ 18 := by
  sorry

end OeisA097913

end
