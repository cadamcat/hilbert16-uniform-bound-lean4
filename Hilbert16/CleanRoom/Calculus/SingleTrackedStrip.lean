import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.RequestRooms.AngularRooms
/-! # Individual tracked members of bounded ordinary strips -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FramePolynomial JointGrowth
open scoped Topology

/-- Each member has its own vanishing real jets at infinity. The sum over
the finite ordinary coordinates provides the modulus for this singleton.
Source: `03-separation.tex:78–85,106–112`, `04-calculus.tex:73–77`. -/
theorem StripTests.slowAfter_single {n : ℕ} {b : Space n} {ι : Type}
    (O : StripTests n b ι) (i : ι) :
    (O.reindex (fun _ : Unit => i)).SlowAfter (fun _ => O.start i) := by
  intro a positive
  let value (u : ℝ) := ∑ j : Fin n, ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖
  have vanish : Tendsto value atTop (𝓝 0) := by
    have tend (j : Fin n) : Tendsto (fun u => ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖)
        atTop (𝓝 0) := by
      have ht := (O.test a i).slow_jets j a positive le_rfl
      rw [O.test_reference] at ht
      simpa only [norm_zero] using ht.norm
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => tend j)
  refine ⟨⟨value, fun u => Finset.sum_nonneg fun _ _ => norm_nonneg _, vanish⟩, fun _ j u _ => ?_⟩
  exact Finset.single_le_sum (f := fun l => ‖realJet a (fun v => (O.reference i v l : ℂ)) u‖)
    (fun l _ => norm_nonneg _) (Finset.mem_univ j)

namespace JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {W : PacketRequest m n k b} {ι : Type}

/-- The family estimates of one answer on a common bounded strip. Small
jets about the tuning anchors are in the family and Taylor controls.
Each member has its own return to the germ.
Source: `03-separation.tex:78–112,142–172`, `04-calculus.tex:46–77,95–127,223–241`. -/
structure WindowTrackedFamily (V : ServedChart C) (near : Set (ComplexSpace n))
    (growth : PacketRequest m n k b → ℝ) (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) : Prop where
  strips : ∃ (O : StripTests n b ι) (box : Set (ComplexSpace n)),
    (∀ i, (A.test i).path.domain = univ) ∧ FrameReferences V.chart A ∧ IsCompact box ∧ box ⊆ near ∧
    (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) ∧
    (∀ i, (A.test i).ordinary = O.test W.jetOrder i) ∧
    (∀ i, O.start i ≤ (A.test i).workingAnchor - W.backstep) ∧
    O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - W.backstep)
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)
  angular : A.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)
  lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog
  power : ∃ p, 2 < p ∧ p ≤ V.power ∧ ∀ i, (A.test i).geometry.sidePower = p
  labels : ∀ L, L.Refines W → PacketLabelGrowth A E L (growth L)

/-- A family with a common slow strip has the bounded form as well. -/
theorem TrackedFamily.window {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (T : TrackedFamily V near growth A E) :
    WindowTrackedFamily V near growth A E := by
  obtain ⟨O, box, tracked⟩ := T.strips
  exact ⟨⟨O, box, tracked.whole, tracked.references, tracked.compact, tracked.inside,
    tracked.range, tracked.ordinary, tracked.started, (tracked.slow.slowAbout _).later tracked.started⟩,
    tracked.explicit, T.angular, T.taylor, T.lifts, T.power, T.labels⟩

/-- A member of the bounded family uses the original tracked history type,
with its own vanishing ordinary jets. -/
theorem WindowTrackedFamily.member {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (T : WindowTrackedFamily V near growth A E) (i : ι) :
    TrackedFamily V near growth (A.reindex (fun _ : Unit => i)) (fun _ => E i) := by
  obtain ⟨O, box, whole, references, compact, inside, range, ordinary, started, _⟩ := T.strips
  obtain ⟨angles, side, inAngles⟩ := T.angular
  obtain ⟨p, low, high, power⟩ := T.power
  refine ⟨⟨O.reindex (fun _ => i), box, ?_⟩, ⟨angles, side, fun _ => inAngles i⟩, ?_,
    fun _ => T.lifts i, ⟨p, low, high, fun _ => power i⟩, ?_⟩
  · exact { whole := fun _ => whole i
            references := fun _ => references i
            compact := compact
            inside := inside
            range := fun _ => range i
            slow := O.slowAfter_single i
            ordinary := fun _ => ordinary i
            started := fun _ => started i
            explicit := fun _ => T.explicit i }
  · exact T.taylor.map fun H => ⟨H.constant, H.constant_positive, H.smallJets,
      fun _ => H.real_jet_bound i, fun L _ => H.positive_jet_small L i, fun _ => H.comparison i⟩
  · exact fun L fit => framePolyLabelGrowth_reindex A E (fun _ => i) L _ (T.labels L fit)

#print axioms StripTests.slowAfter_single
#print axioms TrackedFamily.window
#print axioms WindowTrackedFamily.member

end JointGrowth
end Hilbert16.CleanRoom
