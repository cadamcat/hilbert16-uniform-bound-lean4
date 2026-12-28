import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Differentiating a stored Taylor expression at ordinary inputs

Use the positive ambient expression and its restriction before
substitution. At every ordinary variation the differentiated
comparison is made on the actual independent variables.
Source: `05-elimination.tex:264–281,305–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy depth pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time s : ℕ → ℕ} {h : I.Earlier E} {old : J.Earlier U}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}

set_option maxHeartbeats 1800000 in
theorem ordinaryInputJets.stored (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ U.field.core.realDomain)
    (prior : R.ordinaryInputJets h old p proj pw (order + 1) accuracy)
    (power : 1 ≤ pw) (one : 1 ≤ order) (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (pf : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (pg : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter R.augmented.transverseIndex x))
    (u : Space (U.n + U.k) → ℝ)
    (oldValue : ∀ x ∈ U.field.core.realDomain, u x = J.history.value g (J.inputAt U old x))
    (v : Space (E.n + E.k) → ℝ)
    (read : ∀ x ∈ E.field.core.realDomain,
      v x = reverseTaylor R.augmented.transverseIndex depth (I.history.value f) (I.inputAt E h x)) :
    R.ordinaryJets h p pw order accuracy 0 u v := by
  intro Z tail fixed a w
  obtain ⟨tr, admitted⟩ := fixed.projection track inside
  obtain ⟨lim, pos, K, size⟩ := equation.current calculus tail
  have units := pos.and (lim.eventually (ge_mem_nhds one_pos))
  have weak := units.mono fun _ hi => And.intro hi.1.le hi.2
  have room := (E.ordinary_room_at tail.tracks_anchors
    (Eventually.of_forall fun i => tail.inside _ (Z.anchors.admissible i)) weak).raise_power weak
      (Nat.zero_le pw)
  have target := p.ordinary_room_at (pw := pw) (u := a) tr admitted weak
  have small : ∃ K : ℝ, ∀ᶠ i in atTop,
      |I.inputAt E h (a i) R.augmented.transverseIndex| ^ 1 ≤ K * w i := by
    refine ⟨K, ?_⟩
    filter_upwards [size] with i hi
    rw [Endpoint.inputAt_trans h tail] at hi
    rw [pow_one]
    exact hi
  obtain ⟨cmp, grow⟩ := (prior Z tail fixed).section_polynomial R.augmented tail.tracks_anchors tr
    room target lim units small power one paid hd f ok' pf g ok pg atZero
  have nonneg := pos.mono fun _ hi => hi.le
  have openU : IsOpen (p.project ⁻¹' U.field.core.realDomain) := by
    rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
    exact U.field.core.realDomain_open.preimage (ContinuousLinearMap.continuous _)
  refine ⟨NearIn.of_room cmp (room.inter target nonneg) (E.field.core.realDomain_open.inter openU)
      (fun _ x hx => (read x hx.1).symm) (fun _ x hx => (oldValue _ hx.2).symm) nonneg, ?_⟩
  obtain ⟨c, hc, ev⟩ := target
  refine grow.congr ⟨c, hc, ?_⟩ nonneg
  filter_upwards [ev] with i hi x hx
  filter_upwards [openU.mem_nhds (hi hx)] with y hy
  exact (oldValue _ hy).symm

#print axioms ordinaryInputJets.stored

end Hilbert16.CleanRoom.LiftRequest
