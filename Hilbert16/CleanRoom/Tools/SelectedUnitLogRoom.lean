import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RegularUnitLogRoom
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthScale
/-! # The regular multiplier on a selected reference power room

A regular multiplier is a positive calculated formula with a
strictly positive limiting value. Its first jets are bounded on a
power room in the retained free slice, and a smaller room keeps its
value above a fixed positive number. Thus its logarithm also has a
bounded first derivative on this room. Source:
`05-elimination.tex:120–131,156–173,264–293,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width.Regular

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k a pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {w : StageWidth I} {free : Fin a → Fin I.k} {s : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
/-- The actual regular unit has bounded logarithmic first derivatives
on a power room chosen before any record displacement is requested. -/
theorem selected_unit_log_room (reg : w.Regular I) (calculus : Packages.FormulaPacketClosure source)
    (hs : StrictMono s) (power : 1 ≤ pw) (room : RoomIn (I.anchors.point ∘ s) (w.current I ∘ I.anchors.point ∘ s) pw
      (frozenSlice free (I.anchors.point ∘ s)) I.field.core.realDomain) :
    let q := I.anchors.point ∘ s
    let ρ := w.current I ∘ q
    let unit := I.history.value w.unit
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ i in atTop, ∀ x ∈ region q ρ pw (frozenSlice free q) c i,
        0 < unit x ∧ ContDiffAt ℝ 1 unit x) ∧
      LogJetBound (region q ρ pw (frozenSlice free q) c)
        ρ 1 (Real.log ∘ unit) := by
  let q := I.anchors.point ∘ s
  let ρ := w.current I ∘ q
  let f := I.history.value w.unit
  have pos := hs.tendsto_atTop.eventually reg.vanishes.1
  have vanishes := reg.vanishes.2.comp hs.tendsto_atTop
  have units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1 :=
    pos.and (vanishes.eventually (ge_mem_nhds one_pos))
  obtain ⟨d,hd,limit⟩ := reg.2.2
  obtain ⟨ok,result,_⟩ := (calculus.1 I).1 w.unit reg.1
  have tr : Tracks I.anchors.point I.b q s := Tracks.self hs.tendsto_atTop I.anchors.ordinary_converges
  have cut := RoomIn.of_restriction_tracking result.1 I.anchors tr room (units.mono fun _ h => ⟨h.1.le, h.2⟩)
  have grow := I.history.growIn_value_tracking w.unit ok (result.2.2.2 reg.2.1) 1 tr vanishes pos (frozenSlice free q) cut
  let Φ := fun (_ : ℕ) (x : Space (I.n+I.k)) (_ : Fin 1) => f x
  have lim : Tendsto (fun i => Φ i (q i)) atTop (𝓝 fun _ => d) :=
    tendsto_pi_nhds.mpr fun _ => limit.comp hs.tendsto_atTop
  obtain ⟨c,hc,small⟩ := ball_of_limit (Φ := Φ) (fun _ => grow) (frozenSlice_convex _ _)
    (Eventually.of_forall (frozenSlice_anchor _ _)) lim power vanishes units (half_pos hd)
  obtain ⟨c',K,hc',hK,bound⟩ := grow
  let C := min c c'
  have control : ∀ᶠ i in atTop, ∀ x ∈ region q ρ pw (frozenSlice free q) C i,
      d/2 ≤ f x ∧ ContDiffAt ℝ 1 f x ∧ ‖fderiv ℝ f x‖ ≤ K := by
    filter_upwards [small,bound,units] with i hs hb hu x hx
    have inside := mem_region_of_le (pow_nonneg hu.1.le _) (min_le_left c c') hx
    have inside' := mem_region_of_le (pow_nonneg hu.1.le _) (min_le_right c c') hx
    have near := (dist_le_pi_dist _ _ (0 : Fin 1)).trans_lt (mem_ball.mp (hs x inside))
    rw [Real.dist_eq,abs_lt] at near
    have positive : d/2 ≤ f x := by change -(d/2) < f x-d ∧ f x-d < d/2 at near; linarith
    refine ⟨positive,(hb x inside').1,?_⟩
    have jet := (hb x inside').2 1 le_rfl
    simpa only [pow_zero,mul_one,norm_iteratedFDeriv_one] using jet
  refine ⟨C,lt_min hc hc',control.mono fun _ h x hx => ⟨(half_pos hd).trans_le (h x hx).1,(h x hx).2.1⟩,
    (d/2)⁻¹ * K,by positivity,0,?_⟩
  filter_upwards [control] with i hi x hx j lo upper
  obtain rfl : j=1 := by omega
  obtain ⟨lower,smooth,der⟩ := hi x hx
  have positive : 0 < f x := (half_pos hd).trans_le lower
  rw [norm_iteratedFDeriv_one,pow_zero,mul_one]
  change ‖fderiv ℝ (fun x => Real.log (f x)) x‖ ≤ _
  rw [fderiv.log (smooth.differentiableAt one_ne_zero) positive.ne',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive)]
  exact mul_le_mul (inv_anti₀ (half_pos hd) lower) der (norm_nonneg _) (inv_nonneg.mpr (half_pos hd).le)

#print axioms selected_unit_log_room

end Hilbert16.CleanRoom.Width.Regular
