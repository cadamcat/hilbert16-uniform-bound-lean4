import Hilbert16.Separation.ComplexFlags
import Hilbert16.Separation.Flags
/-!
Finite triangular evaluation of lifted logarithmic flags.
The exact dependent expressions from §2, lines 40–49 and 73–76, determine
a unique complex realization from the free logarithms and backgrounds.
A finite-depth evaluation stabilizes after at most the number of nodes.
-/

open Set Filter
open scoped Topology BigOperators

namespace Hilbert16.Separation

universe u
variable {ι : Type u} {l : Filter ι} {m : ℕ}

namespace LogarithmicFlag

/-- Finite-depth evaluation of the exact triangular expressions. -/
noncomputable def complexLogApprox (F : LogarithmicFlag l m)
    (free background : Fin m → ℂ) : ℕ → Fin m → ℂ
  | 0, _ => 0
  | n + 1, i => match F.node i with
    | none => free i
    | some r => (∑ j, (r.coefficient j : ℂ) *
        Complex.exp (complexLogApprox F free background n j)) + background i

/-- A node's value stabilizes once the depth reaches the number of nodes at
or after it. Earlier coefficients vanish, so only stabilized later nodes enter. -/
theorem complexLogApprox_succ_eq (F : LogarithmicFlag l m)
    (free background : Fin m → ℂ) (n : ℕ) (i : Fin m)
    (hi : m - i.val ≤ n) :
    F.complexLogApprox free background (n + 1) i =
      F.complexLogApprox free background n i := by
  induction n generalizing i with
  | zero =>
    have hilt := i.isLt
    omega
  | succ n ih =>
    cases hnode : F.node i with
    | none => simp only [complexLogApprox, hnode]
    | some r =>
      rw [complexLogApprox, complexLogApprox, hnode]
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · have hj : m - j.val ≤ n := by
          have hjlt := j.isLt
          have hij' : i.val < j.val := hij
          omega
        rw [ih j hj]
      · simp [r.coefficient_eq_zero_of_le (le_of_not_gt hij)]

/-- Evaluation at the full finite flag depth. -/
noncomputable def complexLog (F : LogarithmicFlag l m)
    (free background : Fin m → ℂ) : Fin m → ℂ :=
  F.complexLogApprox free background m

/-- The finite evaluation satisfies every exact dependent equation. -/
theorem complexLog_isRealization (F : LogarithmicFlag l m)
    (free background : Fin m → ℂ) :
    F.IsComplexRealization (F.complexLog free background) background := by
  intro i r hr
  change F.complexLogApprox free background m i =
    (∑ j, (r.coefficient j : ℂ) *
      Complex.exp (F.complexLogApprox free background m j)) + background i
  calc
    _ = F.complexLogApprox free background (m + 1) i :=
      (F.complexLogApprox_succ_eq free background m i (Nat.sub_le _ _)).symm
    _ = _ := by simp only [complexLogApprox, hr]

/-- Free logarithms are retained exactly by finite evaluation. -/
theorem complexLog_free (F : LogarithmicFlag l m) (free background : Fin m → ℂ)
    {i : Fin m} (hi : F.IsFree i) : F.complexLog free background i = free i := by
  have hnode : F.node i = none := hi
  calc
    _ = F.complexLogApprox free background (m + 1) i :=
      (F.complexLogApprox_succ_eq free background m i (Nat.sub_le _ _)).symm
    _ = _ := by simp only [complexLogApprox, hnode]

/-- Every realization with the specified free inputs is the finite evaluation. -/
theorem complexLog_eq_of_realization (F : LogarithmicFlag l m)
    {free background f : Fin m → ℂ} (hf : F.IsComplexRealization f background)
    (hfree : ∀ i, F.IsFree i → f i = free i) : f = F.complexLog free background :=
  IsComplexRealization.ext F hf (F.complexLog_isRealization free background)
    (fun i hi => (hfree i hi).trans (F.complexLog_free free background hi).symm)
    (fun _ _ => rfl)

/-- Arbitrary complex free logarithms and backgrounds have one unique exact
triangular realization. This assertion includes existence by finite evaluation. -/
theorem existsUnique_complexRealization (F : LogarithmicFlag l m)
    (free background : Fin m → ℂ) :
    ∃! f : Fin m → ℂ, F.IsComplexRealization f background ∧
      ∀ i, F.IsFree i → f i = free i := by
  refine ⟨F.complexLog free background,
    ⟨F.complexLog_isRealization free background, fun _ hi =>
      F.complexLog_free free background hi⟩, ?_⟩
  intro f hf
  exact F.complexLog_eq_of_realization hf.1 hf.2

/-- Only free input values and dependent background values affect evaluation. -/
theorem complexLog_congr (F : LogarithmicFlag l m)
    {free free' background background' : Fin m → ℂ}
    (hfree : ∀ i, F.IsFree i → free i = free' i)
    (hbackground : ∀ i, F.IsDependent i → background i = background' i) :
    F.complexLog free background = F.complexLog free' background' :=
  IsComplexRealization.ext F (F.complexLog_isRealization free background)
    (F.complexLog_isRealization free' background')
    (fun i hi => by rw [F.complexLog_free free background hi,
      F.complexLog_free free' background' hi, hfree i hi]) hbackground

end LogarithmicFlag

namespace ComplexFlagDetermination

variable {l : Filter ℝ} {F : LogarithmicFlag l m} {D : Set ℂ}

/-- Construct an actual selected determination from free functions and
backgrounds with their specified real values on the comparison domain. -/
noncomputable def ofFree (F : LogarithmicFlag l m) (D : Set ℂ)
    (free background : Fin m → ℂ → ℂ)
    (hfree : ∀ i, F.IsFree i → ∀ u : ℝ, (u : ℂ) ∈ D →
      free i u = (Real.log (F.scales.value i u) : ℂ))
    (hbackground : ∀ i, F.IsDependent i → ∀ u : ℝ, (u : ℂ) ∈ D →
      background i u = (F.background i u : ℂ)) : ComplexFlagDetermination F D where
  logarithm := fun i z => F.complexLog (fun j => free j z) (fun j => background j z) i
  background := background
  realization := fun z _ => F.complexLog_isRealization
    (fun j => free j z) (fun j => background j z)
  free_real := fun i hi u hu =>
    (F.complexLog_free _ _ hi).trans (hfree i hi u hu)
  background_real := hbackground

/-- The constructed logarithms retain every specified free function. -/
theorem ofFree_logarithm_free (free background : Fin m → ℂ → ℂ)
    (hfree : ∀ i, F.IsFree i → ∀ u : ℝ, (u : ℂ) ∈ D →
      free i u = (Real.log (F.scales.value i u) : ℂ))
    (hbackground : ∀ i, F.IsDependent i → ∀ u : ℝ, (u : ℂ) ∈ D →
      background i u = (F.background i u : ℂ))
    {i : Fin m} (hi : F.IsFree i) (z : ℂ) :
    (ofFree F D free background hfree hbackground).logarithm i z = free i z :=
  F.complexLog_free _ _ hi

/-- Smooth free functions and backgrounds yield an actual smooth determination
at the specified order on the same domain. -/
theorem contDiffOn_ofFree_logarithm (free background : Fin m → ℂ → ℂ)
    (hfree : ∀ i, F.IsFree i → ∀ u : ℝ, (u : ℂ) ∈ D →
      free i u = (Real.log (F.scales.value i u) : ℂ))
    (hbackground : ∀ i, F.IsDependent i → ∀ u : ℝ, (u : ℂ) ∈ D →
      background i u = (F.background i u : ℂ)) {n : ℕ∞}
    (hfree_smooth : ∀ i, F.IsFree i → ContDiffOn ℝ n (free i) D)
    (hbackground_smooth : ∀ i, F.IsDependent i → ContDiffOn ℝ n (background i) D)
    (i : Fin m) : ContDiffOn ℝ n
      ((ofFree F D free background hfree hbackground).logarithm i) D := by
  apply ComplexFlagDetermination.contDiffOn_logarithm
  · intro j hj
    exact (hfree_smooth j hj).congr (fun z _ => ofFree_logarithm_free _ _ _ _ hj z)
  · exact hbackground_smooth

end ComplexFlagDetermination
end Hilbert16.Separation

#print axioms Hilbert16.Separation.LogarithmicFlag.complexLogApprox_succ_eq
#print axioms Hilbert16.Separation.LogarithmicFlag.complexLog_isRealization
#print axioms Hilbert16.Separation.LogarithmicFlag.existsUnique_complexRealization
#print axioms Hilbert16.Separation.ComplexFlagDetermination.ofFree
#print axioms Hilbert16.Separation.ComplexFlagDetermination.contDiffOn_ofFree_logarithm
