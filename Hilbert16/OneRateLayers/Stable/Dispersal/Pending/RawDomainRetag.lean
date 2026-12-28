import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralAnalytic
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCentralOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Retagging raw label domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem tag_cast {d : ℕ} {g h : LiftedFunction (FlagLift F) d}
    (e : g = h) (r : g.Representative) : g.tag r = h.tag (e ▸ r) := by
  cases e
  rfl

private theorem mem_domain_cast {d : ℕ} {g h : LiftedFunction (FlagLift F) d}
    (e : g = h) (r : g.Representative) (x : ComplexSpace d) :
    x ∈ g.domain r ↔ x ∈ h.domain (e ▸ r) := by
  cases e
  rfl

/-- Transport a retagging witness across an equality of lifted functions whose
domain ignores the representative. `t0` is the requested tag; `t` is a
representative of the target function carrying that tag. -/
private theorem retag_of_tag_domain {d : ℕ} {g h : LiftedFunction (FlagLift F) d}
    (e : g = h) (r : g.Representative) (t : h.Representative) (t0 : FlagLift F)
    {x : ComplexSpace d} (hx : x ∈ g.domain r) (htag : h.tag t = t0)
    (hdom : ∀ s₁ s₂ : h.Representative, h.domain s₁ = h.domain s₂) :
    ∃ s : g.Representative, g.tag s = t0 ∧ x ∈ g.domain s := by
  refine ⟨e.symm ▸ t, (tag_cast e.symm t).symm.trans htag, ?_⟩
  have hx' : x ∈ h.domain (e ▸ r) := (mem_domain_cast e r x).mp hx
  exact (mem_domain_cast e.symm t x).mp ((hdom (e ▸ r) t) ▸ hx')

/- The central, absent, terminal and prefix cases use lifted functions whose
representatives have identity tags and domains independent of the tag.
Split the raw-label and prefix cases, then retain the same point at the requested tag.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`; `08-mixed.tex:438–517,1138–1225`. -/
/-- Every covered raw point has a representative at any prescribed flag lift. -/
theorem stableJet_raw_domain_retag (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) :
    ∀ sign α (r : ((stableJet X C hC A word).raw sign α).Representative) (t : FlagLift F) x,
      x ∈ ((stableJet X C hC A word).raw sign α).domain r →
        ∃ s, ((stableJet X C hC A word).raw sign α).tag s = t ∧ x ∈ ((stableJet X C hC A word).raw sign α).domain s := by
  classical
  intro sign α r t x hx
  let E := stableChartExtension A
  let Y := stableChartData A
  let hsm := stablePrefixSmooth_chartData X C word A
  let tree := stableTree X C A word
  let pre := stablePrefixRaw X C hC A word E Y hsm
  have hraw : (stableJet X C hC A word).raw sign α = stableRaw Φ Y word tree pre sign α := rfl
  by_cases hroot : α.1 = 0
  · have hfun : stableRaw Φ Y word tree pre sign α = stableCentral Φ Y word := by
      unfold stableRaw
      rw [ite_eq_left hroot]
    exact retag_of_tag_domain (hraw.trans hfun) r t t hx
      (by unfold stableCentral ExactZeroCharts.holomorphicLiftedFunction; rfl)
      (fun _ _ => by unfold stableCentral ExactZeroCharts.holomorphicLiftedFunction; rfl)
  · -- A label with nonzero level exists only for `m > 0`, so the root test stays ahead of the terminal test.
    have _hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact False.elim <| hroot <| Fin.ext <| by
          have : α.1.val < 1 := α.1.isLt
          omega
      · exact hm
    by_cases habs : labelAbsent tree sign α
    · have hfun : stableRaw Φ Y word tree pre sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold stableRaw
        rw [ite_eq_right hroot, ite_eq_left habs]
      exact retag_of_tag_domain (hraw.trans hfun) r t t hx
        (by unfold zeroLifted ExactZeroCharts.holomorphicLiftedFunction; rfl)
        (fun _ _ => by unfold zeroLifted ExactZeroCharts.holomorphicLiftedFunction; rfl)
    · by_cases hterm : α.1 = Fin.last m
      · let c := flagCoefficient ((tree.array sign).coeff
          (exponentOfCoordinates m (leafExponent α hterm)))
        have hfun : stableRaw Φ Y word tree pre sign α =
            ordinaryCoefficientLift c (FlagLift F) := by
          unfold stableRaw
          rw [ite_eq_right hroot, ite_eq_right habs, dite_eq_left hterm]
        exact retag_of_tag_domain (hraw.trans hfun) r t t hx
          (by unfold ordinaryCoefficientLift ExactZeroCharts.holomorphicLiftedFunction; rfl)
          (fun _ _ => by unfold ordinaryCoefficientLift ExactZeroCharts.holomorphicLiftedFunction; rfl)
      · by_cases hlead : α.1.val ≤ (stableLeadNode A).val
        · have hpre : pre sign α = stableCentral Φ Y word := by
            unfold pre stablePrefixRaw
            rw [dite_eq_left hlead]
          have hfun : stableRaw Φ Y word tree pre sign α = stableCentral Φ Y word := by
            unfold stableRaw
            rw [ite_eq_right hroot, ite_eq_right habs, dite_eq_right hterm, hpre]
          exact retag_of_tag_domain (hraw.trans hfun) r t t hx
            (by unfold stableCentral ExactZeroCharts.holomorphicLiftedFunction; rfl)
            (fun _ _ => by unfold stableCentral ExactZeroCharts.holomorphicLiftedFunction; rfl)
        · have hfun : stableRaw Φ Y word tree pre sign α = pre sign α := by
            unfold stableRaw
            rw [ite_eq_right hroot, ite_eq_right habs, dite_eq_right hterm]
          let Q : LiftedFunction (FlagLift F) (n + k) := {
            Representative := FlagLift F
            tag := id
            domain := fun _ => stablePrefixDomain X C word Y α.1.val
            domain_open := fun _ => isOpen_stablePrefixDomain X C word Y α.1.val
            value := fun _ => stablePrefixValue X C word Y α.1.val
              (Nat.lt_succ_iff.mp α.1.isLt) α.2
            smooth := fun _ => (hsm α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
              (by omega)).of_le le_top
            overlap := fun _ _ _ _ _ => rfl }
          have hlate : pre sign α = Q := by
            unfold pre stablePrefixRaw
            rw [dite_eq_right hlead]
          exact retag_of_tag_domain (hraw.trans (hfun.trans hlate)) r t t hx
            (by unfold Q; rfl)
            (fun _ _ => by unfold Q; rfl)

end Hilbert16.OneRateLayers
