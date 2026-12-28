import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.OpeningComparison
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInterior
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.SectionValues
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackedReverse
import Hilbert16.Retest.PrefixSupport
/-! # The actual reverse polynomial and the old section monomial

Evaluate the Taylor remainder after the full lifted input map.
At transverse zero the monomial is the one on the section. A
second comparison there moves the lower arguments to the old
ones at the same independent point.
Source: `05-elimination.tex:264–281,283–317,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k pw order budget accuracy extra cnt depth : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J E U : Endpoint source}
  {h : I.Earlier E} {old : J.Earlier U} {p : CommonInputs U E extra}
  {proj : CommonInputs J I 1} {ρ : ℕ → ℝ} {free : Fin cnt → Fin E.k} {s : ℕ → ℕ}

theorem Endpoint.nonnegative_packet (I : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (ν : Space I.m) (nn : 0 ≤ exponentOfCoordinates I.m ν) :
    ∃ ok : (I.history.packet (.monomial ν)).isSome,
      ((I.history.packet (.monomial ν)).get ok).Positive := by
  obtain ⟨ok, _, _⟩ := (calculus.1 I).1 (.monomial ν) trivial
  refine ⟨ok, (I.history.formula_bounded (.monomial ν) trivial ok ?_).2⟩
  intro γ hγ
  rw [show γ = ν from hγ]
  exact monomial_boundedNear I.field I.anchors ν nn

set_option maxHeartbeats 1600000 in
theorem InputJetsAt.section_polynomial {u : ℕ → Space (E.n + E.k)} {l : ℕ → ℕ}
    (near : InputJetsAt old h p proj free u ρ pw (order + 1) accuracy) (sec : SectionOf I J)
    (atNew : Tracks E.anchors.point E.b u l)
    (track : Tracks U.anchors.point U.b (p.project ∘ u) s)
    (room : RoomIn u ρ pw (frozenSlice free u)
      E.field.core.realDomain)
    (target : RoomIn u ρ pw (frozenSlice free u)
      (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto ρ atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (small : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt E h (u i) sec.transverseIndex| ^ 1 ≤
      K * ρ i)
    (power : 1 ≤ pw) (one : 1 ≤ order)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (positive' : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (positive : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter sec.transverseIndex x)) :
    let T := reverseTaylor sec.transverseIndex depth (I.history.value f)
    let t := J.history.value g ∘ J.inputAt U old ∘ p.project
    NearIn u ρ pw (frozenSlice free u)
      order accuracy (fun _ => T ∘ I.inputAt E h) (fun _ => t) ∧
    GrowIn u ρ pw (frozenSlice free u)
      order 0 (fun _ => t) := by
  intro T t
  let w := Fin.cast sec.1.symm (Fin.last J.n)
  have center : I.b w = 0 :=
    (Fin.heq_fun_iff sec.1).mp (Endpoint.restrict_base sec.2.2.2.1 sec.2.2.2.2).1 w
  have pos := units.mono fun _ h => h.1.le
  obtain ⟨interiorRoom, compare, grow⟩ :=
    near.section_values track target lim units one paid g ok positive
  have opened := interiorRoom.interior_of_near J.field.core.realDomain_open near pos
  have rev := h.reverse_pullback_at atNew f ok' positive' w center depth order accuracy 1 le_rfl
    one (by omega) (by omega) power lim units free room small
  rw [I.history.reverse_value] at rev
  refine ⟨NearIn.trans ?_ compare pos, grow⟩
  refine NearIn.of_room rev opened isOpen_interior (fun _ _ _ => rfl) ?_ pos
  intro i x hx
  have inside := interior_subset hx
  exact (atZero (I.inputAt E h x) inside).symm

#print axioms InputJetsAt.section_polynomial

set_option maxHeartbeats 1600000 in
theorem InputsNear.section_polynomial
    (near : InputsNear old h p proj free ρ pw budget) (sec : SectionOf I J)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (room : RoomIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      E.field.core.realDomain)
    (target : RoomIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto (ρ ∘ I.indexAt E h) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt E h) i ∧ (ρ ∘ I.indexAt E h) i ≤ 1)
    (small : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt E h (E.anchors.point i) sec.transverseIndex| ^ 1 ≤
      K * (ρ ∘ I.indexAt E h) i)
    (power : 1 ≤ pw) (one : 1 ≤ order) (enough : order + 1 + accuracy ≤ budget)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (f : PacketFormula (I.d + 1) I.n I.m I.k)
    (ok' : (I.history.packet f).isSome) (positive' : ((I.history.packet f).get ok').Positive)
    (g : PacketFormula (J.d + 1) J.n J.m J.k)
    (ok : (J.history.packet g).isSome) (positive : ((J.history.packet g).get ok).Positive)
    (atZero : ∀ x, proj.project x ∈ J.field.core.realDomain →
      J.history.value g (proj.project x) =
        I.history.value f (transverseCenter sec.transverseIndex x)) :
    let T := reverseTaylor sec.transverseIndex depth (I.history.value f)
    let t := J.history.value g ∘ J.inputAt U old ∘ p.project
    NearIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      order accuracy (fun _ => T ∘ I.inputAt E h) (fun _ => t) ∧
    GrowIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      order 0 (fun _ => t) := by
  have close : InputJetsAt old h p proj free E.anchors.point (ρ ∘ I.indexAt E h)
      pw (order + 1) accuracy := near.coordinates_at_pair (units.mono fun _ hi => hi.1.le) enough
  exact close.section_polynomial sec (Tracks.self tendsto_id E.anchors.ordinary_converges)
    track room target lim units small power one paid hd f ok' positive' g ok positive atZero

#print axioms InputsNear.section_polynomial

set_option maxHeartbeats 1600000 in
theorem InputsNear.monomial_polynomial (calculus : Packages.FormulaPacketClosure source)
    (near : InputsNear old h p proj free ρ pw budget) (sec : SectionOf I J)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (track : Tracks U.anchors.point U.b (p.project ∘ E.anchors.point) s)
    (room : RoomIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      E.field.core.realDomain)
    (target : RoomIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      (p.project ⁻¹' U.field.core.realDomain))
    (lim : Tendsto (ρ ∘ I.indexAt E h) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt E h) i ∧ (ρ ∘ I.indexAt E h) i ≤ 1)
    (small : ∃ K : ℝ, ∀ᶠ i in atTop, |I.inputAt E h (E.anchors.point i) sec.transverseIndex| ^ 1 ≤
      K * (ρ ∘ I.indexAt E h) i)
    (power : 1 ≤ pw) (one : 1 ≤ order) (enough : order + 1 + accuracy ≤ budget)
    (paid : pw < accuracy) (hd : order + accuracy ≤ depth)
    (same : J.m = I.m) (ν : Space J.m) (nn : 0 ≤ exponentOfCoordinates J.m ν) :
    let T := reverseTaylor sec.transverseIndex depth (monomialValue I.field (ν ∘ Fin.cast same.symm))
    let t := monomialValue J.field ν ∘ J.inputAt U old ∘ p.project
    NearIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      order accuracy (fun _ => T ∘ I.inputAt E h) (fun _ => t) ∧
    GrowIn E.anchors.point (ρ ∘ I.indexAt E h) pw (frozenSlice free E.anchors.point)
      order 0 (fun _ => t) := by
  let a := ν ∘ Fin.cast same.symm
  obtain ⟨ok, positive⟩ := J.nonnegative_packet calculus ν nn
  obtain ⟨ok', positive'⟩ := I.nonnegative_packet calculus a (exponent_nonnegative_cast same ν nn)
  refine near.section_polynomial sec track room target lim units small power one enough paid hd
    (.monomial a) ok' positive' (.monomial ν) ok positive ?_
  intro x hx
  have read := sec.monomial_project proj lower sec.transverseIndex rfl same.symm a x hx
  simp only [a, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at read
  exact read

#print axioms Endpoint.nonnegative_packet
#print axioms InputsNear.monomial_polynomial

end Hilbert16.CleanRoom
