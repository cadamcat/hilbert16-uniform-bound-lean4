import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.FarRegion
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.SquareRealReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The real square equation at single far real points

The estimates of the real square equation hold at every real point whose ordinary and unknown
coordinates are near the ordinary point of the old chart and whose free coordinates are read far out on
a tuned free path. The strip tests through the point are chosen inside the proof. The neighbourhood does
not depend on the backstep of the family, for its paths are tuned about earlier anchors as well.
Source: `02-flags.tex:288–336`; `04-calculus.tex:46–77,197–241,540–605,675–687,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- One neighbourhood, one finite order, and for each family one bound, one lead and one threshold of the lower ends
serve the real square equation at all real points of the neighbourhood over the far columns of its tuned paths,
explicit from their working starts, a lead
past a lower end beyond the cut where that threshold is ready and from one unit before which the free inputs stay in the
room. Source: `04-calculus.tex:46–77,197–241,540–605,675–687`. -/
theorem squarePointReads (S : RealSquarePacketSystem P) {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (large : 2 < power) (serves : ServesFrame S.context mark order power)
    (slow : SlowBackgrounds S.context) (anchors : PacketRegimeWitness C₀)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) S.context power mark) (d : ℕ) :
    ∃ (N : Set (Space (n + q))) (jets : ℕ), IsOpen N ∧ Fin.append b u ∈ N ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
        (∀ i, TunedFreeRules (A.test i).path) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∃ (start : RateThreshold m) (M : ℝ) (lead : ℝ → ℝ → ℝ), CommonFar A start ∧ 0 < M ∧
          (∀ weight ε, 0 ≤ lead weight ε) ∧
        ∀ weight ε : ℝ, 0 < ε → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ i (lower t : ℝ), (A.test i).workingAnchor - R₁.backstep < lower →
            FreeRay S.context (A.test i).path (lower - 1) → start.Ready (A.test i).path lower →
            lower + lead weight ε < t → far.Ready (A.test i).path t →
            ∀ v ∈ N, ∀ z : Space ((n + k) + q),
              squareRealProjection n k q z = Fin.append v (pathFreePoint (A.test i).path t) →
              SquareRealRead S d M weight ε z (fun l => (A.test i).path.referenceLog (F.freeNode l) t)
                (Blueprint.complexify v) := by
  obtain ⟨near, jets, room, reads⟩ := squareRealReads S large serves slow anchors laws d 1
  obtain ⟨box, N, compact, fit, opened, inside, strips⟩ :=
    exists_pointStrips_slow (Fin.append b u) room.opened room.contains
  refine ⟨N, jets, opened, inside, fun {n₁ b₁ R₁ ι} A jetOrder taylorOrder tuned explicit => ?_⟩
  -- the same paths about earlier anchors have a short backstep
  obtain ⟨A', same⟩ := exists_earlierFamily A tuned one_pos
  -- strips through every point at every time, started at every whole number of units before it
  let κ := {p : ι × ℝ × Space (n + q) × ℕ // p.2.2.1 ∈ N}
  obtain ⟨O, range, value, -, flat⟩ := strips 1 one_pos κ (fun a => a.1.2.1) (fun a => a.1.2.2.1) fun a => a.2
  let O' := O.withStart fun a => a.1.2.1 - a.1.2.2.2 - 1
  obtain ⟨start, M, lead, commonStart, positive, lead0, small⟩ := reads (A'.reindex fun a : κ => a.1.1) jetOrder
    taylorOrder le_rfl (fun a => (same a.1.1).2.2.2.1) (fun a => (same a.1.1).2.2.2.2.2.2 (explicit a.1.1)) O' box
    compact fit range (fun back => flat fun a => O'.start a - back)
  refine ⟨start, M, lead, commonStart, positive, lead0, fun weight ε hε => ?_⟩
  obtain ⟨far, common, read⟩ := small weight ε hε
  refine ⟨far, common, fun i lower t cut ray readyStart before ready v hv z projection => ?_⟩
  let a : κ := ⟨(i, t, v, ⌈t - lower⌉₊), hv⟩
  have point : O'.reference a t = v := value a
  obtain ⟨free, reference, cuts, _⟩ := same i
  have moved {H : RateThreshold m} (commonH : CommonFar A H) {s : ℝ} (h : H.Ready (A.test i).path s) :
      H.Ready (A'.test i).path s := fun e he => by
    rw [(commonH e he).eval_congr (P := (A.test i).path) (Q := (A'.test i).path) fun l =>
      ⟨congrFun (congrFun reference l) s, congrArg (fun f : ℝ → ℝ => deriv f s) (congrFun reference l)⟩]
    exact h e he
  have early : O'.start a ≤ lower := by
    change t - (⌈t - lower⌉₊ : ℝ) - 1 ≤ lower
    linarith [Nat.le_ceil (t - lower)]
  have h := read a lower t (cuts.le.trans_lt cut) early
    (fun s hs => by
      change (fun j => (Complex.exp ((A'.test i).path.freeLog s j)).re) ∈ _
      rw [free]
      exact ray s hs) (moved commonStart readyStart) before (moved common ready) z
    (by
      rw [projection]
      change _ = Fin.append (O'.reference a t) (fun j => (Complex.exp ((A'.test i).path.freeLog t j)).re)
      rw [point, free]
      rfl)
  rw [point] at h
  change SquareRealRead S d M weight ε z (fun l => (A'.test i).path.referenceLog (F.freeNode l) t)
    (Blueprint.complexify v) at h
  rwa [reference] at h

#print axioms squarePointReads

end Hilbert16.CleanRoom
