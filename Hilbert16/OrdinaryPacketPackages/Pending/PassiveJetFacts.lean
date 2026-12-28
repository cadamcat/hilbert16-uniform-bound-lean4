import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.PacketCalculus.LiftedDerivatives
/-! # Jets of functions pulled back along the passive projection -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Filter
open scoped Topology
open Hilbert16.Blueprint

private theorem passiveUnliftIndex_passiveInputIndex (n q k : ℕ)
    (i : Fin (n + k)) :
    passiveUnliftIndex n q k (passiveInputIndex n q k i) = some i := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [passiveUnliftIndex, passiveInputIndex]
  · intro j
    simp [passiveUnliftIndex, passiveInputIndex]

private theorem passiveInputIndex_eq_of_unliftIndex (n q k : ℕ)
    (j : Fin ((n + q) + k)) (i : Fin (n + k))
    (h : passiveUnliftIndex n q k j = some i) :
    passiveInputIndex n q k i = j := by
  apply Fin.ext
  cases j using Fin.addCases with
  | left jo =>
      cases jo using Fin.addCases with
      | left jo =>
          simp [passiveUnliftIndex] at h
          subst i
          simp [passiveInputIndex]
      | right jp => simp [passiveUnliftIndex] at h
  | right jf =>
      simp [passiveUnliftIndex] at h
      subst i
      simp [passiveInputIndex]

private theorem passiveInputProjection_single (n q k : ℕ)
    (j : Fin ((n + q) + k)) (z : ℂ) :
    passiveInputProjection (𝕜 := ℂ) n q k
        (Pi.single j z : ComplexSpace ((n + q) + k)) =
      (passiveUnliftIndex n q k j).elim 0
        (fun i => (Pi.single i z : ComplexSpace (n + k))) := by
  funext i
  change ((Pi.single j z : ComplexSpace ((n + q) + k))
    (passiveInputIndex n q k i)) = _
  rw [Pi.single_apply]
  cases h : passiveUnliftIndex n q k j with
  | none =>
      simp only [Option.elim_none]
      by_cases hij : passiveInputIndex n q k i = j
      · have h' := passiveUnliftIndex_passiveInputIndex n q k i
        rw [hij, h] at h'
        contradiction
      · simp [hij]
  | some j' =>
      simp only [Option.elim_some]
      by_cases hij : passiveInputIndex n q k i = j
      · have h' := passiveUnliftIndex_passiveInputIndex n q k i
        rw [hij, h] at h'
        have hieq : i = j' := (Option.some.inj h').symm
        subst i
        simp [hij]
      · have hi : i ≠ j' := by
          intro heq
          subst i
          have h' := passiveInputIndex_eq_of_unliftIndex n q k j j' h
          rw [h'] at hij
          exact hij rfl
        simp [hij, hi]

private theorem passiveUnliftWord_cons_some (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (v : List (ComplexDerivativeSlot (n + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (i : Fin (n + k)) (hj : passiveUnliftIndex n q k j = some i)
    (hw : passiveUnliftWord n q k w = some v) :
    passiveUnliftWord n q k ((j, t) :: w) = some ((i, t) :: v) := by
  have hw' : List.mapM
      (fun s : ComplexDerivativeSlot ((n + q) + k) =>
        (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)) w = some v := by
    simpa only [passiveUnliftWord] using hw
  simp only [passiveUnliftWord, List.mapM_cons, hj, Option.map_some]
  simp [hw']

private theorem passiveUnliftWord_cons_none_index (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (hj : passiveUnliftIndex n q k j = none) :
    passiveUnliftWord n q k ((j, t) :: w) = none := by
  simp [passiveUnliftWord, List.mapM_cons, hj]

private theorem passiveUnliftWord_cons_none_tail (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k))) (j : Fin ((n + q) + k)) (t : Bool)
    (hw : passiveUnliftWord n q k w = none) :
    passiveUnliftWord n q k ((j, t) :: w) = none := by
  cases hj : passiveUnliftIndex n q k j with
  | none => exact passiveUnliftWord_cons_none_index n q k w j t hj
  | some i =>
      have hw' : List.mapM
          (fun s : ComplexDerivativeSlot ((n + q) + k) =>
            (passiveUnliftIndex n q k s.1).map fun i => (i, s.2)) w = none := by
        simpa only [passiveUnliftWord] using hw
      simp [passiveUnliftWord, List.mapM_cons, hj, hw']

private theorem passiveUnliftWord_eq_some_iff (n q k : ℕ)
    (w : List (ComplexDerivativeSlot ((n + q) + k)))
    (v : List (ComplexDerivativeSlot (n + k)))
    (h : passiveUnliftWord n q k w = some v) :
    passiveLiftWord n q k v = w := by
  induction w generalizing v with
  | nil =>
      simp only [passiveUnliftWord, List.mapM_nil] at h
      cases v <;> simp [passiveLiftWord] at h ⊢
  | cons s w ih =>
      simp only [passiveUnliftWord, List.mapM_cons] at h
      cases hi : passiveUnliftIndex n q k s.1 with
      | none => simp [hi] at h
      | some i =>
          simp only [hi, Option.map_some] at h
          cases hu : passiveUnliftWord n q k w with
          | none =>
              have hu' : List.mapM
                  (fun t : ComplexDerivativeSlot ((n + q) + k) =>
                    (passiveUnliftIndex n q k t.1).map fun i => (i, t.2)) w = none := by
                simpa only [passiveUnliftWord] using hu
              rw [hu'] at h
              simp at h
          | some u =>
              have hu' : List.mapM
                  (fun t : ComplexDerivativeSlot ((n + q) + k) =>
                    (passiveUnliftIndex n q k t.1).map fun i => (i, t.2)) w = some u := by
                simpa only [passiveUnliftWord] using hu
              rw [hu'] at h
              simp at h
              have hv : (i, s.2) :: u = v := h
              subst v
              simp only [passiveLiftWord, List.map_cons, passiveLiftSlot]
              exact congrArg₂ List.cons
                (congrArg (fun x => (x, s.2))
                  (passiveInputIndex_eq_of_unliftIndex n q k s.1 i hi))
                (ih u hu)

private theorem passiveJet_projection (n q k : ℕ)
    {g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))}
    (hU : IsOpen U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ (w : List (ComplexDerivativeSlot ((n + q) + k)))
      (x : ComplexSpace ((n + q) + k)),
      passiveInputProjection (𝕜 := ℂ) n q k x ∈ U →
      match passiveUnliftWord n q k w with
      | none => complexIndependentJet w (g ∘ passiveInputProjection (𝕜 := ℂ) n q k) x = 0
      | some v => complexIndependentJet w (g ∘ passiveInputProjection (𝕜 := ℂ) n q k) x =
          complexIndependentJet v g (passiveInputProjection (𝕜 := ℂ) n q k x) := by
  intro w
  induction w with
  | nil =>
      intro x hx
      simp [passiveUnliftWord, complexIndependentJet]
  | cons s w ih =>
      intro x hx
      let P : ComplexSpace ((n + q) + k) →L[ℂ] ComplexSpace (n + k) :=
        passiveInputProjection n q k
      let PR : ComplexSpace ((n + q) + k) →L[ℝ] ComplexSpace (n + k) := P.restrictScalars ℝ
      have hxP : P x ∈ U := hx
      have hpre : IsOpen (P ⁻¹' U) := hU.preimage P.continuous
      cases hu : passiveUnliftWord n q k w with
      | none =>
          have hnone := passiveUnliftWord_cons_none_tail n q k w s.1 s.2 hu
          rw [hnone]
          change fderiv ℝ (complexIndependentJet w (g ∘ P)) x
            (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
          have hev : complexIndependentJet w (g ∘ P) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
            filter_upwards [hpre.mem_nhds hxP] with y hy
            simpa only [P, hu] using ih y hy
          rw [hev.fderiv_eq]
          simp
      | some v =>
          have hJ : ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet v g) U :=
            Hilbert16.PacketCalculus.independentJet_smooth hU hg v
          have hdiff : DifferentiableAt ℝ (complexIndependentJet v g) (P x) :=
            (hJ.contDiffAt (hU.mem_nhds hxP)).differentiableAt (by simp)
          have hcomp : HasFDerivAt (fun y => complexIndependentJet v g (P y))
              ((fderiv ℝ (complexIndependentJet v g) (P x)).comp PR) x :=
            hdiff.hasFDerivAt.comp x PR.hasFDerivAt
          have hev : complexIndependentJet w (g ∘ P) =ᶠ[𝓝 x]
              fun y => complexIndependentJet v g (P y) := by
            filter_upwards [hpre.mem_nhds hxP] with y hy
            simpa only [P, hu] using ih y hy
          cases hi : passiveUnliftIndex n q k s.1 with
          | none =>
            have hword : passiveUnliftWord n q k (s :: w) = none := by
              exact passiveUnliftWord_cons_none_index n q k w s.1 s.2 hi
            rw [hword]
            change fderiv ℝ (complexIndependentJet w (g ∘ P)) x
              (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
            rw [hev.fderiv_eq, hcomp.fderiv]
            rw [ContinuousLinearMap.comp_apply]
            change fderiv ℝ (complexIndependentJet v g) (P x)
              (passiveInputProjection (𝕜 := ℂ) n q k
                (Pi.single s.1 (if s.2 then Complex.I else 1))) = 0
            rw [passiveInputProjection_single, hi]
            simp
          | some i =>
            have hword : passiveUnliftWord n q k (s :: w) = some ((i, s.2) :: v) := by
              exact passiveUnliftWord_cons_some n q k w v s.1 s.2 i hi hu
            rw [hword]
            change fderiv ℝ (complexIndependentJet w (g ∘ P)) x
              (Pi.single s.1 (if s.2 then Complex.I else 1)) =
                complexIndependentJet ((i, s.2) :: v) g (P x)
            rw [hev.fderiv_eq, hcomp.fderiv]
            rw [ContinuousLinearMap.comp_apply]
            change fderiv ℝ (complexIndependentJet v g) (P x)
              (passiveInputProjection (𝕜 := ℂ) n q k
                (Pi.single s.1 (if s.2 then Complex.I else 1))) = _
            rw [passiveInputProjection_single, hi]
            rfl

/-- Unlifting inverts lifting of derivative words; jets of `g ∘ projection`
along a lifted word are the old jets at the projected point, and vanish along
any word with a passive slot (the function is constant in passive directions).
Source: 04-calculus.tex:90–100 (raw labels are local functions of the inputs),
1089–1144 (passive inputs). -/
theorem passiveJetFacts (n q k : ℕ) : PassiveJetFacts n q k := by
  have hLift : ∀ v, passiveUnliftWord n q k (passiveLiftWord n q k v) = some v := by
    intro v
    induction v with
    | nil => rfl
    | cons s v ih =>
        exact passiveUnliftWord_cons_some n q k (passiveLiftWord n q k v) v
          (passiveInputIndex n q k s.1) s.2 s.1
          (passiveUnliftIndex_passiveInputIndex n q k s.1) ih
  have hUnlift : ∀ w v, passiveUnliftWord n q k w = some v →
      passiveLiftWord n q k v = w := by
    intro w v hw
    exact passiveUnliftWord_eq_some_iff n q k w v hw
  refine ⟨hLift, hUnlift, ?_⟩
  intro g U hU hg x hx
  constructor
  · intro v
    have h := passiveJet_projection n q k hU hg (passiveLiftWord n q k v) x hx
    rw [hLift v] at h
    exact h
  · intro w hw
    simpa only [hw] using passiveJet_projection n q k hU hg w x hx

end Hilbert16.OrdinaryPacketPackages
