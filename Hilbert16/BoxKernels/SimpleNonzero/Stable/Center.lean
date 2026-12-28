import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.TerminalModels.BoundedActionStableField
import Hilbert16.TerminalModels.ComplexActionField
/-!
# Centers and complex rooms of the explicit stable specs

The parameters of a stable passage of a root branch are the ordinary block
`ω`, the anchored profile amplitudes `χ`, the ratio `δ = γ / q` and the
relative length `M = S / q`. A center has `ω` within half the room of a
realized ordinary block, small amplitudes, `|δ| ≤ 1/32` and `M ∈ [0, 3]`. The
complex room of a spec is the set of arguments with time within `1/32` of
`[0, 1]`, state within half the room and parameters within a fixed small
radius of the center.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The parameter dimension `(ω, χ, δ, M)` of the stable specs of a box. -/
abbrev StDim (N : TerminalBoxForm P ε) : ℕ := N.factor.ordinaryCount + (N.profiles.count + 1) + 2

/-- The real exponents of the slow profiles. -/
def nzExp (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0) :
    Fin (N.profiles.count + 1) → ℝ :=
  fun j => ((nonzeroSlow N hlam).exponent j : ℝ)

variable {N : TerminalBoxForm P ε}

theorem nzExp_abs_le (hlam : N.clockPower ≠ 0) (j : Fin (N.profiles.count + 1)) :
    |nzExp N hlam j| ≤ addExpSum (nonzeroSlow N hlam) := by
  unfold addExpSum nzExp
  have h := Finset.single_le_sum (f := fun j : Fin (nonzeroSlow N hlam).count =>
    |((nonzeroSlow N hlam).exponent j : ℝ)| + 1 / |((nonzeroSlow N hlam).exponent j : ℝ)|)
    (fun j _ => by positivity) (Finset.mem_univ j)
  have : 0 ≤ 1 / |((nonzeroSlow N hlam).exponent j : ℝ)| := by positivity
  exact le_trans (le_add_of_nonneg_right this) h

/-- The parameter radius of the explicit stable specs of a branch. -/
def stParamR (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) : ℝ :=
  min (1 / 64) (Fm.radius / (4 * Real.exp (addExpSum (nonzeroSlow N hlam))))

theorem stParamR_pos (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) :
    0 < stParamR Fm hlam :=
  lt_min (by norm_num) (div_pos Fm.radius_positive (by positivity))

/-- A center of an explicit stable spec. -/
structure StCenter (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) where
  ω0 : Space N.factor.ordinaryCount
  χ0 : Space (N.profiles.count + 1)
  δ0 : ℝ
  M0 : ℝ
  hω0 : ∃ x ∈ Fm.supp,
    ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2
  hχ0 : ‖χ0‖ * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ Fm.radius / 4
  hδ0 : |δ0| ≤ 1 / 32
  hM0 : M0 ∈ Icc (0 : ℝ) 3

/-- The parameter point of a center. -/
def StCenter.pt {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (C : StCenter Fm hlam) :
    Space (StDim N) :=
  slowActionParameter C.ω0 C.χ0 C.δ0 C.M0

/-- The parameter block of a complex stable argument. -/
def stParamC (x : ComplexSpace (2 + StDim N)) : ComplexSpace (StDim N) :=
  fun l => x (Fin.natAdd 2 l)

/-- The profile amplitudes of a stable parameter point. -/
def stChi (η : Space (StDim N)) : Space (N.profiles.count + 1) :=
  fun j => η (Fin.castAdd 2 (Fin.natAdd N.factor.ordinaryCount j))

/-- The complex room of an explicit stable spec. -/
def stDom (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (c : Space (StDim N)) :
    Set (ComplexSpace (2 + StDim N)) :=
  {x | (∃ s ∈ Icc (0 : ℝ) 1,
      ‖slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x - (s : ℂ)‖ <
        1 / 32) ∧
    ‖slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x‖ <
      Fm.radius / 2 ∧
    ‖stParamC x - complexify c‖ < stParamR Fm hlam}

theorem stDom_open (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (c : Space (StDim N)) :
    IsOpen (stDom Fm hlam c) := by
  have ht : Continuous fun x : ComplexSpace (2 + StDim N) =>
      slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x :=
    continuous_apply _
  have hv : Continuous fun x : ComplexSpace (2 + StDim N) =>
      slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x :=
    continuous_apply _
  have hp : Continuous fun x : ComplexSpace (2 + StDim N) => stParamC x :=
    continuous_pi fun l => continuous_apply _
  have h1 : IsOpen {x : ComplexSpace (2 + StDim N) | ∃ s ∈ Icc (0 : ℝ) 1,
      ‖slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x - (s : ℂ)‖ <
        1 / 32} := by
    have : {x : ComplexSpace (2 + StDim N) | ∃ s ∈ Icc (0 : ℝ) 1,
        ‖slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1) x - (s : ℂ)‖ <
          1 / 32} = ⋃ s ∈ Icc (0 : ℝ) 1, {x | ‖slowActionTime (a := N.factor.ordinaryCount)
            (n := N.profiles.count + 1) x - (s : ℂ)‖ < 1 / 32} := by
      ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [this]
    exact isOpen_biUnion fun s _ => isOpen_lt (ht.sub continuous_const).norm continuous_const
  exact h1.inter ((isOpen_lt hv.norm continuous_const).inter
    (isOpen_lt (hp.sub continuous_const).norm continuous_const))

theorem stDom_of_blocks (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (c : Space (StDim N))
    {t v : ℂ} {η : ComplexSpace (StDim N)}
    (ht : ∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < 1 / 32) (hv : ‖v‖ < Fm.radius / 2)
    (hη : ‖η - complexify c‖ < stParamR Fm hlam) :
    Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η ∈ stDom Fm hlam c := by
  have e1 : slowActionTime (a := N.factor.ordinaryCount) (n := N.profiles.count + 1)
      (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η :
        ComplexSpace (2 + StDim N)) = t := rfl
  have e2 : slowActionState (a := N.factor.ordinaryCount) (n := N.profiles.count + 1)
      (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η :
        ComplexSpace (2 + StDim N)) = v := rfl
  have e3 : stParamC (N := N) (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => v)) η :
      ComplexSpace (2 + StDim N)) = η := by
    funext l; simp only [stParamC]; exact Fin.append_right _ _ l
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact ht
  · rw [e2]; exact hv
  · rw [e3]; exact hη

end Hilbert16.BoxKernels
