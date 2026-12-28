import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Damped additive specs of a root branch with nonzero time exponent

The additive equation `v_w = σ (1 + γ/w) v + w⁻¹ ĝ(ω, (Y, γ/w), v)` of a root
branch is the damped additive model whose slow profiles are the `Y_j`, with
exponents `r_j / λ`, and `γ / w`, with exponent `-1`; its field is `ĝ` with
the ordinary block as parameters, centred at an ordinary block within half
the room of a realized one, with all radii half the room of the form.
Source: 10-terminal.tex:281–330; 06-additive.tex:28–61.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set

/-- A bounded analytic field pulled back along a complex-linear map that keeps
real points real, with the same bound. -/
def fieldPull {m n : ℕ} (F : BoundedAnalyticField n)
    (T : ComplexSpace m →L[ℂ] ComplexSpace n)
    (hT : ∀ x : Space m, ∀ j, (T (complexify x) j).im = 0) : BoundedAnalyticField m where
  domain := T ⁻¹' F.domain
  domain_open := F.domain_open.preimage T.continuous
  value := fun w => F.value (T w)
  analytic := fun w hw => (F.analytic _ hw).comp (T.analyticAt w)
  bound := F.bound
  bound_positive := F.bound_positive
  bounded := fun w hw => F.bounded _ hw
  real_values := by
    intro x hx
    have hreal : T (fun j => (x j : ℂ)) = complexify (fun j => (T (complexify x) j).re) := by
      funext j
      apply Complex.ext
      · rfl
      · simp only [complexify, Complex.ofReal_im]
        exact hT x j
    have hx' : (fun j => ((fun j => (T (complexify x) j).re) j : ℂ)) ∈ F.domain := by
      have : T (fun j => (x j : ℂ)) ∈ F.domain := hx
      rw [hreal] at this
      exact this
    show (F.value (T fun j => (x j : ℂ))).im = 0
    rw [hreal]
    exact F.real_values _ hx'

theorem fieldPull_realValue {m n : ℕ} (F : BoundedAnalyticField n)
    (T : ComplexSpace m →L[ℂ] ComplexSpace n)
    (hT : ∀ x : Space m, ∀ j, (T (complexify x) j).im = 0) (x : Space m) :
    (fieldPull F T hT).realValue x = F.realValue (fun j => (T (complexify x) j).re) := by
  have hreal : T (fun j => (x j : ℂ)) = complexify (fun j => (T (complexify x) j).re) := by
    funext j
    apply Complex.ext
    · rfl
    · simp only [complexify, Complex.ofReal_im]
      exact hT x j
  show (F.value (T fun j => (x j : ℂ))).re = (F.value (fun j => (_ : ℂ))).re
  rw [hreal]
  rfl

section Perm

variable (k r : ℕ)

/-- The complex-linear map `(X, v, η) ↦ (η, X, v)`. -/
def addPermLin : ComplexSpace (r + 1 + k) →ₗ[ℂ] ComplexSpace (k + r + 1) where
  toFun w := Fin.append (Fin.append (fun l => w (Fin.natAdd (r + 1) l))
    (fun j => w (Fin.castAdd k (Fin.castAdd 1 j))))
    (fun _ : Fin 1 => w (Fin.castAdd k (Fin.natAdd r 0)))
  map_add' w w' := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp
    · simp
  map_smul' c w := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp
    · simp

/-- The permutation as a continuous linear map. -/
def addPerm : ComplexSpace (r + 1 + k) →L[ℂ] ComplexSpace (k + r + 1) :=
  LinearMap.toContinuousLinearMap (addPermLin k r)

theorem addPerm_apply (w : ComplexSpace (r + 1 + k)) :
    addPerm k r w = Fin.append (Fin.append (fun l => w (Fin.natAdd (r + 1) l))
      (fun j => w (Fin.castAdd k (Fin.castAdd 1 j))))
      (fun _ : Fin 1 => w (Fin.castAdd k (Fin.natAdd r 0))) := rfl

theorem addPerm_real (x : Space (r + 1 + k)) (j) : (addPerm k r (complexify x) j).im = 0 := by
  rw [addPerm_apply]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) j
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp [complexify]
  · simp [complexify]

theorem addPerm_append (X : ComplexSpace r) (v : ℂ) (η : ComplexSpace k) :
    addPerm k r (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η) =
      Fin.append (Fin.append η X) (fun _ : Fin 1 => v) := by
  rw [addPerm_apply]
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp only [Fin.append_left, Fin.append_right]
  · simp only [Fin.append_left, Fin.append_right]

theorem addPerm_re_append (X : Space r) (v : ℝ) (η : Space k) :
    (fun j => (addPerm k r (complexify (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η)) j).re) =
      mkArg η X v := by
  have hc : complexify (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η) =
      Fin.append (Fin.append (complexify X) (fun _ : Fin 1 => (v : ℂ))) (complexify η) := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp [complexify]
    · simp [complexify]
  rw [hc, addPerm_append]
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m <;> simp [mkArg, complexify]
  · simp [mkArg]

end Perm

section Spec

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- Permuted arguments near a realized ordinary block lie in the remainder room. -/
theorem addPerm_mem (Fm : SimpleNonzeroForm N) (ω0 : Space N.factor.ordinaryCount)
    (x : Space (a + 2)) (hx : x ∈ Fm.supp)
    (hxω : ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2)
    (X : ComplexSpace (N.profiles.count + 1)) (v : ℂ) (η : ComplexSpace N.factor.ordinaryCount)
    (hX : ‖X‖ < Fm.radius / 2) (hv : ‖v‖ < Fm.radius / 2)
    (hη : ‖η - complexify ω0‖ < Fm.radius / 2) :
    (Fin.append (Fin.append η X) (fun _ : Fin 1 => v) :
      ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) ∈ Fm.remA.domain := by
  have hR := Fm.radius_positive
  apply Fm.remA_room x hx
  · have e : argOrdC (Fin.append (Fin.append η X) (fun _ : Fin 1 => v) :
        ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) = η := by
      funext l; simp [argOrdC]
    rw [e]
    have h2 : ‖complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ <
        Fm.radius / 2 := by
      have : complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) =
          complexify (ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) := by
        funext l; simp [complexify]
      rw [this, Hilbert16.TerminalAnnuli.norm_complexify]; exact hxω
    calc ‖η - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖
        ≤ ‖η - complexify ω0‖ +
          ‖complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < Fm.radius / 2 + Fm.radius / 2 := add_lt_add hη h2
      _ = Fm.radius := by ring
  · have e : argProfC (Fin.append (Fin.append η X) (fun _ : Fin 1 => v) :
        ComplexSpace (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) = X := by
      funext j; simp [argProfC]
    rw [e]; linarith
  · have hl : (Fin.last (N.factor.ordinaryCount + (N.profiles.count + 1)) :
        Fin (N.factor.ordinaryCount + (N.profiles.count + 1) + 1)) =
        Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 1) := rfl
    rw [hl, Fin.append_right]
    linarith

/-- The damped additive spec of a root branch with sign `σ`, centred at an
ordinary block within half the room of a realized one. -/
abbrev nonzeroAddSpec (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (σ : ℝ)
    (hσ : σ = -1 ∨ σ = 1) (ω0 : Space N.factor.ordinaryCount)
    (hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2) :
    AdditiveASpec where
  slow := nonzeroSlow N hlam
  ordinaryDimension := N.factor.ordinaryCount
  field := fieldPull Fm.remA (addPerm N.factor.ordinaryCount (N.profiles.count + 1))
    (addPerm_real N.factor.ordinaryCount (N.profiles.count + 1))
  stateRadius := Fm.radius / 2
  stateRadius_positive := by linarith [Fm.radius_positive]
  parameterCenter := ω0
  parameterRadius := Fm.radius / 2
  parameterRadius_positive := by linarith [Fm.radius_positive]
  profileRadius := Fm.radius / 2
  profileRadius_positive := by linarith [Fm.radius_positive]
  larger_room := by
    intro X v η hX hv hη
    obtain ⟨x, hx, hxω⟩ := hω0
    show addPerm _ _ (Fin.append (Fin.append X (fun _ : Fin 1 => v)) η) ∈ Fm.remA.domain
    rw [addPerm_append]
    exact addPerm_mem Fm ω0 x hx hxω X v η hX hv hη
  zero_profiles := by
    intro v η hv hη
    obtain ⟨x, hx, hxω⟩ := hω0
    show Fm.remA.value (addPerm _ _ (Fin.append (Fin.append 0 (fun _ : Fin 1 => v)) η)) = 0
    rw [addPerm_append]
    have hmem := addPerm_mem Fm ω0 x hx hxω 0 v η (by simpa using half_pos Fm.radius_positive)
      hv hη
    refine Fm.remA_zero _ hmem ?_
    funext j; simp [argProfC]
  sign := σ
  sign_choice := hσ

theorem additiveARoomData_nonzeroAddSpec (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) (ω0 : Space N.factor.ordinaryCount)
    (hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 2) :
    additiveARoomData (nonzeroAddSpec Fm hlam σ hσ ω0 hω0) =
      nonzeroRoomData N hlam σ (Fm.remA.bound / (Fm.radius / 2)) := rfl

end Spec

end Hilbert16.BoxKernels
