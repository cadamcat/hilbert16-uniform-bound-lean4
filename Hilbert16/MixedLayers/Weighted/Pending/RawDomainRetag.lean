import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Retagging raw label domains -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- A lifted function with one representative per tag and one common domain keeps
every covered point at the requested tag. -/
private theorem constant_domain_retag {d : ℕ} {g h : LiftedFunction (FlagLift F) d}
    (e : g = h)
    (hdom : ∀ r s : h.Representative, h.domain r = h.domain s)
    (hsurj : ∀ t : FlagLift F, ∃ s : h.Representative, h.tag s = t)
    (r : g.Representative) (t : FlagLift F) (x : ComplexSpace d)
    (hx : x ∈ g.domain r) :
    ∃ s : g.Representative, g.tag s = t ∧ x ∈ g.domain s := by
  subst e
  obtain ⟨s, hs⟩ := hsurj t
  refine ⟨s, hs, ?_⟩
  rw [← hdom r s]
  exact hx

/- The central, absent, terminal and prefix cases use lifted functions whose
representatives have identity tags and domains independent of the tag.
Split the raw-label and prefix cases, then retain the same point at the requested tag.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`; `08-mixed.tex:438–517,1138–1225`. -/
/-- Every covered raw point has a representative at any prescribed flag lift. -/
theorem MixedWeightedChart.raw_domain_retag (X : MixedWeightedChart word A) (array : PairedArray m n b) :
    ∀ sign α (r : ((X.jet array).raw sign α).Representative) (t : FlagLift F) x,
      x ∈ ((X.jet array).raw sign α).domain r →
        ∃ s, ((X.jet array).raw sign α).tag s = t ∧ x ∈ ((X.jet array).raw sign α).domain s := by
  classical
  intro sign α r t x hx
  let T := supportPacketTree array X.monoid X.monoid_finite
  have hex : ∃ h : LiftedFunction (FlagLift F) (n + k),
      (X.jet array).raw sign α = h ∧
      (∀ r s : h.Representative, h.domain r = h.domain s) ∧
      (∀ t : FlagLift F, ∃ s : h.Representative, h.tag s = t) := by
    change ∃ h : LiftedFunction (FlagLift F) (n + k),
      mixedRaw X.centralLifted T X.prefixRaw sign α = h ∧
      (∀ r s : h.Representative, h.domain r = h.domain s) ∧
      (∀ t : FlagLift F, ∃ s : h.Representative, h.tag s = t)
    unfold mixedRaw
    -- Root before terminal: when `m = 0` the only label is both.
    by_cases hroot : α.1 = 0
    · rw [if_pos hroot]
      exact ⟨X.centralLifted, rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
    · by_cases habsent : labelAbsent T sign α
      · rw [if_neg hroot, if_pos habsent]
        exact ⟨zeroLifted (FlagLift F) (n + k), rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
      · by_cases hterminal : α.1 = Fin.last m
        · rw [if_neg hroot, if_neg habsent, dif_pos hterminal]
          exact ⟨_, rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
        · rw [if_neg hroot, if_neg habsent, dif_neg hterminal]
          unfold MixedWeightedChart.prefixRaw
          by_cases hlead : α.1.val ≤ X.lead.val
          · rw [if_pos hlead]
            exact ⟨X.centralLifted, rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
          · rw [if_neg hlead]
            by_cases hcharge : 0 ≤ X.charge α.2
            · rw [dif_pos hcharge]
              by_cases hbin : α.1.val < X.binLimit
              · rw [if_pos hbin]
                exact ⟨_, rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
              · rw [if_neg hbin]
                exact ⟨_, rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
            · rw [dif_neg hcharge]
              exact ⟨zeroLifted (FlagLift F) (n + k), rfl, fun _ _ => rfl, fun t => ⟨t, rfl⟩⟩
  obtain ⟨h, e, hdom, hsurj⟩ := hex
  exact constant_domain_retag e hdom hsurj r t x hx

end Hilbert16.MixedLayers
