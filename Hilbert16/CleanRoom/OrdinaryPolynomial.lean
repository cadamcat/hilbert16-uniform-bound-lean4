import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OrdinaryReverse
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionPolynomial
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.StoredTaylorUnit
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The polynomial denominator on a full ordinary neighborhood

The Taylor displacement and the displacement of the lower inputs
are estimated separately at the current width. The free inputs
in the projected argument agree exactly, even after a solve.
Source: `05-elimination.tex:264–281,295–317,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k accuracy extra depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J W U Z : Endpoint source}
  {h : I.Earlier W} {old : J.Earlier U} {p : CommonInputs U W extra}
  {proj : CommonInputs J I 1} {s : ℕ → ℕ} {w : ℕ → ℝ}

set_option maxHeartbeats 1500000 in
theorem SectionOf.ordinary_section (sec : SectionOf I J)
    (tail : W.Earlier Z)
    (track : Tracks U.anchors.point U.b (p.project ∘ W.inputAt Z tail ∘ Z.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (W.inputAt Z tail (Z.anchors.point i)) ∈ U.field.core.realDomain)
    (lim : Tendsto w atTop (𝓝 0)) (positive : ∀ᶠ i in atTop, 0 < w i)
    (size : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt Z (h.trans tail) (Z.anchors.point i)
      sec.transverseIndex| ≤ K * w i)
    (move : ∀ᶠ i in atTop, dist (proj.project (I.inputAt Z (h.trans tail) (Z.anchors.point i)))
      (J.inputAt U old (p.project (W.inputAt Z tail (Z.anchors.point i)))) ≤ w i ^ (accuracy + 1))
    (hd : accuracy < depth)
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (pf : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (pg : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter sec.transverseIndex x))
    (u : Space (U.n + U.k) → ℝ)
    (oldValue : ∀ x ∈ U.field.core.realDomain, u x = J.history.value g (J.inputAt U old x)) :
    ∀ᶠ i in atTop,
      let x := W.inputAt Z tail (Z.anchors.point i)
      let T := reverseTaylor sec.transverseIndex depth (I.history.value f)
      |T (I.inputAt W h x) - u (p.project x)| ≤
        2 * w i ^ accuracy := by
  let j := Fin.cast sec.1.symm (Fin.last J.n)
  have center : I.b j = 0 :=
    (Fin.heq_fun_iff sec.1).mp (Endpoint.restrict_base sec.2.2.2.1 sec.2.2.2.2).1 j
  have rev := (h.trans tail).ordinary_reverse f ok' pf j center lim positive size hd
  let x := J.inputAt U old ∘ p.project ∘ W.inputAt Z tail ∘ Z.anchors.point
  let y := proj.project ∘ I.inputAt Z (h.trans tail) ∘ Z.anchors.point
  have fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i := by
    refine Eventually.of_forall fun i l => ?_
    have dim := proj.free.symm.trans (Endpoint.inputAt_free h).choose
    simp only [x, y, id_eq, Function.comp_apply, Endpoint.inputAt_trans h tail,
      projected_free h proj _ _ dim, selected_free old p _ _ dim]
  have dom : ∀ᶠ i in atTop, x i ∈ J.field.core.realDomain :=
    inside.mono fun _ hi => old.inside _ hi
  have change := J.ordinary_variation (old.tracks track inside) dom lim positive fixed move
    g ok pg
  filter_upwards [rev, change, inside] with i hi hc hd
  have value : J.history.value g (y i) =
      I.history.value f (transverseCenter sec.transverseIndex
        (I.inputAt Z (h.trans tail) (Z.anchors.point i))) := atZero _ hc.1
  have here := oldValue _ hd
  dsimp only
  rw [← Function.comp_apply (f := I.inputAt W h) (g := W.inputAt Z tail),
    ← Endpoint.inputAt_trans h tail, here, two_mul]
  let T := reverseTaylor sec.transverseIndex depth (I.history.value f)
  have first : |T (I.inputAt Z (h.trans tail) (Z.anchors.point i)) -
      J.history.value g (y i)| ≤ w i ^ accuracy := by rw [value]; exact hi
  exact (abs_sub_le _ (J.history.value g (y i)) _).trans (add_le_add first hc.2)

#print axioms SectionOf.ordinary_section

set_option maxHeartbeats 1500000 in
theorem SectionOf.ordinary_polynomial (sec : SectionOf I J) (calculus : Packages.FormulaPacketClosure source)
    (tail : W.Earlier Z) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (track : Tracks U.anchors.point U.b (p.project ∘ W.inputAt Z tail ∘ Z.anchors.point) s)
    (inside : ∀ᶠ i in atTop, p.project (W.inputAt Z tail (Z.anchors.point i)) ∈ U.field.core.realDomain)
    (lim : Tendsto w atTop (𝓝 0)) (positive : ∀ᶠ i in atTop, 0 < w i)
    (size : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt Z (h.trans tail) (Z.anchors.point i)
      sec.transverseIndex| ≤ K * w i)
    (move : ∀ᶠ i in atTop, dist (proj.project (I.inputAt Z (h.trans tail) (Z.anchors.point i)))
      (J.inputAt U old (p.project (W.inputAt Z tail (Z.anchors.point i)))) ≤ w i ^ (accuracy + 1))
    (hd : accuracy < depth)
    (same : J.m = I.m) (other : U.m = J.m) (ν : Space J.m) (nn : 0 ≤ exponentOfCoordinates J.m ν) :
    ∀ᶠ i in atTop,
      let x := W.inputAt Z tail (Z.anchors.point i)
      let T := reverseTaylor sec.transverseIndex depth (monomialValue I.field (ν ∘ Fin.cast same.symm))
      |T (I.inputAt W h x) - monomialValue U.field (ν ∘ Fin.cast other) (p.project x)| ≤
        2 * w i ^ accuracy := by
  let a := ν ∘ Fin.cast same.symm
  obtain ⟨ok, pos⟩ := J.nonnegative_packet calculus ν nn
  obtain ⟨ok', pos'⟩ := I.nonnegative_packet calculus a (exponent_nonnegative_cast same ν nn)
  refine sec.ordinary_section tail track inside lim positive size move hd
    (.monomial a) ok' pos' (.monomial ν) ok pos ?_ _ (old.monomial_back other ν)
  intro x hx
  have read := sec.monomial_project proj lower sec.transverseIndex rfl same.symm a x hx
  simp only [a, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at read
  exact read

#print axioms SectionOf.ordinary_polynomial

end Hilbert16.CleanRoom
