import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.AbsentRoomGrowth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Absent labels of a stable jet have zero raw jets

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private lemma complexIndependentJet_zero_on_open {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f : ComplexSpace d → ℂ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = 0) : ∀ x ∈ U, complexIndependentJet w f x = 0 := by
  induction w with
  | nil => exact hf
  | cons s rest ih =>
    intro x hx
    change fderiv ℝ (complexIndependentJet rest f) x
      (Pi.single s.1 (if s.2 then Complex.I else 1)) = 0
    have heq : complexIndependentJet rest f =ᶠ[nhds x] fun _ => (0 : ℂ) :=
      by filter_upwards [hU.mem_nhds hx] with y hy; exact ih y hy
    have hfd : HasFDerivAt (complexIndependentJet rest f)
        (0 : ComplexSpace d →L[ℝ] ℂ) x :=
      (hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq heq
    rw [hfd.fderiv]
    simp

private lemma packetLabel_eq_child_of_level {m : ℕ} (label : PacketLabel m) (j : Fin m)
    (h : j.val + 1 = label.1.val) :
    label = PacketLabel.child j
      (fun i => label.2 ⟨i.val, by omega⟩)
      (label.2 ⟨j.val, by omega⟩) := by
  let pref : Space j.val := fun i => label.2 ⟨i.val, by omega⟩
  let c : ℝ := label.2 ⟨j.val, by omega⟩
  have hcoeff : Fin.snoc pref c = fun i : Fin (j.val + 1) => label.2 (Fin.cast h i) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hlast : Fin.cast h (Fin.last j.val) = ⟨j.val, by omega⟩ := by
        apply Fin.ext
        simp [Fin.cast, Fin.val_last]
      simp only [Fin.snoc_last]
      rw [hlast]
    · have hcast : Fin.cast h (Fin.castSucc i) = ⟨i.val, by omega⟩ := by
        apply Fin.ext
        simp [Fin.cast, Fin.val_castSucc]
      rw [Fin.snoc_castSucc, hcast]
  have hindex : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = label.1 := Fin.ext h
  have hchild : PacketLabel.child j pref c = label := by
    unfold PacketLabel.child
    refine Sigma.ext hindex ?_
    apply (Fin.heq_fun_iff h).2
    intro i
    simpa [Fin.cast] using congrFun hcoeff i
  exact hchild.symm

private lemma liftedFunction_value_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) :
    f.value r = g.value (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  rfl

private lemma liftedFunction_domain_transport {Tag : Type} {d : ℕ}
    {f g : LiftedFunction Tag d} (hfg : f = g) (r : f.Representative) (x : ComplexSpace d)
    (hx : x ∈ f.domain r) :
    x ∈ g.domain (Eq.mp (congrArg (fun q => q.Representative) hfg) r) := by
  cases hfg
  exact hx

private lemma stableCore_absent_raw_value_zero (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (sign : Bool) (label : PacketLabel m)
    (ha : labelAbsent (stableTree X C A word) sign label)
    (r : ((stableCore X C hC A word).raw sign label).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ ((stableCore X C hC A word).raw sign label).domain r) :
    ((stableCore X C hC A word).raw sign label).value r x = 0 := by
  obtain ⟨j, hlevel, hnot⟩ := ha
  let pref : Space j.val := fun i => label.2 ⟨i.val, by omega⟩
  let c : ℝ := label.2 ⟨j.val, by omega⟩
  have hchild : label = PacketLabel.child j pref c := by
    exact packetLabel_eq_child_of_level label j hlevel
  let f := (stableCore X C hC A word).raw sign label
  let g := (stableCore X C hC A word).raw sign (PacketLabel.child j pref c)
  have hfg : f = g := congrArg ((stableCore X C hC A word).raw sign) hchild
  let r' : g.Representative := Eq.mp (congrArg (fun q => q.Representative) hfg) r
  have hx' : x ∈ g.domain r' := liftedFunction_domain_transport hfg r x hx
  have hvalue : f.value r x = g.value r' x :=
    congrFun (liftedFunction_value_transport hfg r) x
  exact hvalue.trans ((stableCore X C hC A word).absent_raw sign j pref c hnot r' x hx')

/- Proof sketch. Take `K₀ := 0`, `H₀ := ⟨[]⟩` (no comparisons). For an absent label and `z ∈ belowSide`, `BandRoom.belowSide_subset_domain` and `requested_band` put `z` in the seed domain. Re-evaluation identifies the new raw jet with the seed jet, and `locally_represented` expresses it as an independent jet of a core representative at the test input. The absent-label witness identifies the label with a missing child; the core's `absent_raw` field makes the representative zero throughout its open domain. Its iterated independent jets therefore vanish at the input. Finally `logPlusNorm 0 = 0`. -/
/-- The raw jets of the absent labels of a re-evaluated stable jet vanish, so they grow at constant zero. -/
theorem stable_absentRoomGrowth (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    RawRoomGrowthOn T E' (stableLabelAbsent X C A word) := by
  refine ⟨0, ⟨[]⟩, le_rfl, ?_, ?_⟩
  · intro e he
    simp at he
  · intro i sign j α hl hp word' _hw z hz admitted _hready
    have hzseed : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ :=
      by rwa [← (hE i).domain]
    obtain ⟨_, r, _, hzW, _, hlocal⟩ :=
      ((seed i).raw sign ⟨j.castSucc, α⟩).locally_represented z hzseed
    have hseedjet : ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word'
          (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r)
          ((T.test i).input z) :=
      (hlocal z ⟨hzW, hzseed⟩).2 word'
    have hin : (T.test i).input z ∈
        ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r :=
      (hlocal z ⟨hzW, hzseed⟩).1
    have hrawzero : ∀ x ∈ ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r,
        ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r x = 0 := by
      intro x hx
      exact stableCore_absent_raw_value_zero X C hC A word sign ⟨j.castSucc, α⟩ hp.2 r x hx
    have hzero : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' z = 0 := by
      rw [(hE i).raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed, hseedjet]
      exact complexIndependentJet_zero_on_open word'
        (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r)
        (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain r)
        (((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).domain_open r)
        hrawzero ((T.test i).input z) hin
    rw [hzero]
    simp [logPlusNorm]

end Hilbert16.OneRateLayers
