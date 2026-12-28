import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseProduct
import Hilbert16.CleanRoom.CoarseRegime
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.ReadingProduct
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.ReadsAcross
import Hilbert16.CleanRoom.Tools.SameStageReadsAcross
/-! # The real product of an immediate exit on the original free slice

The scalar estimate holds on the bounded free boxes of every late regime.
The retained readings hold on a common box with the original free inputs
near the anchor. A product restriction therefore keeps the original free
slices at the reference points.
Source: `04-calculus.tex:1107–1125`, `05-elimination.tex:624–626,687–708`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {s : ℕ → ℕ} {w : StageWidth J}

theorem Retention.Starts.product_of_regimes_root (start : p.Starts s)
    (cutsX : X.history.chain.cutsKeepSlices) (cutsJ : J.history.chain.cutsKeepSlices)
    (test : Space (J.n + J.k) → Prop)
    (pay : ∀ B : PacketRegimeWitness J.field.core, ∀ᶠ a in atTop, test (B.point a)) :
    ∃ (U : Set (Space J.n)) (W : Set (Space J.k)) (δ : ℝ),
      Inside J.field.core U W ∧
      (∀ x ∈ productSet U W, p.reads x ∧ test x) ∧ 0 < δ ∧
      ∀ᶠ a in atTop, ∀ x ∈ J.field.core.realDomain, dist x (J.anchors.point a) < δ →
        x ∈ frozenSlice J.oldFree J.anchors.point a → x ∈ productSet U W := by
  obtain ⟨r, c, hr, hc, reads⟩ :=
    start.readsAcross_root_of_cuts cutsX cutsJ (w := fun _ => 1)
      (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) 0
  obtain ⟨u, hu, box⟩ := ordinary_free_box J.anchors test pay 1
  let R := min r u
  have hR : 0 < R := lt_min hr hu
  have near : ∀ᶠ a in atTop, dist (J.field.ordinaryInput (J.anchors.point a)) J.b < R / 2 :=
    J.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hR))
  apply product_reading_room J.anchors J.oldFree (fun x => p.reads x ∧ test x)
  refine ⟨min (min 1 c) (R / 2), lt_min (lt_min one_pos hc) (half_pos hR), ?_⟩
  filter_upwards [reads, box, near] with a ha hb hn
  obtain ⟨ε, hε, applyAt⟩ := ha
  refine ⟨ε, hε, fun x hx close free => ?_⟩
  have d : dist (J.field.ordinaryInput x) (J.field.ordinaryInput (J.anchors.point a)) ≤
      dist x (J.anchors.point a) :=
    (dist_pi_le_iff dist_nonneg).mpr fun j => dist_le_pi_dist _ _ (Fin.castAdd J.k j)
  have short : dist (J.field.ordinaryInput x) J.b < R :=
    (dist_triangle _ _ _).trans_lt ((add_lt_add
      (d.trans_lt (close.trans_le (min_le_right _ _))) hn).trans_eq (add_halves R))
  refine ⟨applyAt x hx ((lt_min_iff.mp short).1) (fun j => ?_) (fun j => ?_), hb x hx ?_ ?_⟩
  · rw [p.oldFree]
    exact free j
  · simp only [pow_zero, mul_one]
    exact (dist_le_pi_dist x _ (Fin.natAdd J.n (p.free j))).trans_lt
      (close.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · intro j
    exact (dist_le_pi_dist (J.field.ordinaryInput x) J.b j).trans_lt (lt_min_iff.mp short).2
  · intro j
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans
      ((close.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le)

theorem Retention.Starts.coarse_product_root (calculus : Packages.FormulaPacketClosure source)
    (start : p.Starts s) (cutsX : X.history.chain.cutsKeepSlices)
    (cutsJ : J.history.chain.cutsKeepSlices) (i : Fin (X.d + 1)) (reg : w.Regular J)
    (small : ∀ nz : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz a| ≤ w.current J (J.anchors.point a) ^ N) (M : ℕ) :
    ∃ (U : Set (Space J.n)) (W : Set (Space J.k)) (δ : ℝ),
      Inside J.field.core U W ∧
      (∀ x ∈ productSet U W, p.reads x ∧ 0 < w.current J x ∧
        |(J.slots (p.slot i)).value x| ≤ w.current J x ^ M) ∧ 0 < δ ∧
      ∀ᶠ a in atTop, ∀ x ∈ J.field.core.realDomain, dist x (J.anchors.point a) < δ →
        x ∈ frozenSlice J.oldFree J.anchors.point a → x ∈ productSet U W :=
  start.product_of_regimes_root cutsX cutsJ _ fun B => Endpoint.coarse_on_regime calculus reg B small M

#print axioms Retention.Starts.product_of_regimes_root
#print axioms Retention.Starts.coarse_product_root

end Hilbert16.CleanRoom
