import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.PlaceReads
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.Retest.PrefixSupport
/-! # The raw functions of the solved core are defined over a served sheet

A label of the solved core reads finitely many old raw functions, at labels which are read. When at the point of a sheet
these old raw functions have representatives with the erased determination, and the Jacobian of the equations does not vanish
there, the raw function of the label has a representative over the input, with the determination of the sheet.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,95–109,905–1004,1018–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (FlagExponent)
open scoped Topology

namespace Reading

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b}
  {sign : Bool} {p : Fin (m + 1)}

/-- One chosen representative with one determination for every raw function which is defined at a point. -/
def chosen (t : Tag) (x : ComplexSpace (N + k)) : Reading At sign p where
  tag := t
  rep s α := {r | ∃ h : Nonempty (RepresentativeAt ((At s).raw sign ⟨p, α⟩) t x), r = h.some.representative}
  same := by
    rintro s α r ⟨h, rfl⟩
    exact h.some.same_lift

theorem chosen_single (t : Tag) (x : ComplexSpace (N + k)) : (chosen (At := At) (sign := sign) (p := p) t x).Single := by
  rintro s α r ⟨h, rfl⟩ r' ⟨h', rfl⟩
  rfl

theorem mem_chosen {s : σ} {α : Space p.val} {t : Tag} {x : ComplexSpace (N + k)}
    (h : Nonempty (RepresentativeAt ((At s).raw sign ⟨p, α⟩) t x)) :
    x ∈ domain s α (chosen (At := At) (sign := sign) (p := p) t x) :=
  ⟨h.some.representative, ⟨h, rfl⟩, h.some.contains⟩

/-- Two readings of one determination agree near a common point. -/
theorem value_germ {s : σ} {α : Space p.val} {ρ ρ' : Reading At sign p} (same : ρ.tag = ρ'.tag) {x : ComplexSpace (N + k)}
    (h : x ∈ domain s α ρ) (h' : x ∈ domain s α ρ') : value s α ρ =ᶠ[𝓝 x] value s α ρ' := by
  obtain ⟨r, hr, xr⟩ := h
  obtain ⟨r', hr', xr'⟩ := h'
  let f := (At s).raw sign ⟨p, α⟩
  filter_upwards [(f.domain_open r).mem_nhds xr, (f.domain_open r').mem_nhds xr'] with y hy hy'
  rw [value_eq hr hy, value_eq hr' hy']
  exact f.overlap r r' ((ρ.same s α r hr).trans (same.trans (ρ'.same s α r' hr').symm)) ⟨hy, hy'⟩

end Reading

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hA : clean = true → A.tree.array.IsPositive)

/-- The Jacobian depends on the equations near the point alone. -/
theorem zeroJacobian_congr {sign : Bool} {p : Fin (m + 1)} {ρ ρ' : Reading (sourceAtlas symbols A) sign p} (same : ρ.tag = ρ'.tag)
    {x : ComplexSpace ((n + q) + k)} (h : ∀ r, x ∈ Reading.domain (.equation r) 0 ρ) (h' : ∀ r, x ∈ Reading.domain (.equation r) 0 ρ') :
    zeroJacobian symbols A sign p ρ x = zeroJacobian symbols A sign p ρ' x := by
  rw [zeroJacobian_value, zeroJacobian_value]
  exact congrArg Matrix.det (funext fun r => funext fun l => (wirt_congr (Reading.value_germ same (h r) (h' r)) _).eq_of_nhds)

/-! ### The old raw functions which a label needs -/

open Classical in
/-- The old raw functions which are read at a label of the solved core: its read set, the equations at the zero prefix, and the
old scalar at the zero prefix. Source: `04-calculus.tex:95–109,1018–1105`. -/
def coverSet (sign : Bool) (x : PacketLabel m) : Finset (Source m q × Space x.1.val) :=
  readSet symbols A clean hA sign x ∪ (insert (.main, 0) (Finset.univ.image fun r : Fin q => (Source.equation r, 0)))

theorem coverSet_old (sign : Bool) (x : PacketLabel m) :
    ↑(coverSet symbols A clean hA sign x) ⊆ oldLabels symbols A clean sign x.1 := by
  classical
  have zero {s : Source m q} (hs : Source.At x.1.val s) (h0 : (0 : FlagExponent m) ∈ sourceLabels clean s) :
      (s, (0 : Space x.1.val)) ∈ oldLabels symbols A clean sign x.1 := by
    have := mem_oldLabels symbols A (clean := clean) (sign := sign) (p := x.1) hs (ν := 0) ⟨zero_reached _ _ _, h0⟩
    rwa [prefixOf_zero] at this
  intro a ha
  rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with h | h
  · exact readSet_old symbols A clean hA sign x (Finset.mem_coe.mpr h)
  · rcases Finset.mem_insert.mp h with rfl | h
    · refine zero trivial ?_
      cases clean with
      | false => trivial
      | true => exact (nonnegExponents m).zero_mem
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
      exact zero trivial (nonnegExponents m).zero_mem

theorem coverSet_read {sign : Bool} {x : PacketLabel m} {a : Source m q × Space x.1.val} (h : a ∈ readSet symbols A clean hA sign x) :
    a ∈ coverSet symbols A clean hA sign x := by
  classical
  exact Finset.mem_union_left _ h

theorem coverSet_main (sign : Bool) (x : PacketLabel m) : (.main, 0) ∈ coverSet symbols A clean hA sign x := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)

theorem coverSet_equation (sign : Bool) (x : PacketLabel m) (r : Fin q) : (.equation r, 0) ∈ coverSet symbols A clean hA sign x := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)))

/-- A raw function of the solved slot has a representative where the old raw functions of its label have one and the Jacobian
does not vanish. Source: `04-calculus.tex:46–57,95–109,1018–1049,1086–1105`. -/
theorem labelRaw_covered (sign : Bool) (x : PacketLabel m) {t : Tag} {w : ComplexSpace ((n + q) + k)}
    (old : ∀ a ∈ coverSet symbols A clean hA sign x,
      Nonempty (RepresentativeAt ((sourceAtlas symbols A a.1).raw sign ⟨x.1, a.2⟩) t w))
    (regular : zeroJacobian symbols A sign x.1 (.full t) w ≠ 0) :
    Nonempty (RepresentativeAt (labelRaw symbols A clean hA sign x) t w) := by
  by_cases h : Kept₀ clean x
  · rw [labelRaw_kept symbols A clean hA sign h]
    obtain ⟨r⟩ := old _ (coverSet_main symbols A clean hA sign x)
    rcases h with rfl | ⟨_, j, rfl⟩
    · have e : (0 : Space (PacketLabel.root m).1.val) = (PacketLabel.root m).2 := funext fun l => l.elim0
      change RepresentativeAt (filledRaw A sign ⟨(PacketLabel.root m).1, 0⟩) t w at r
      rw [e] at r
      change RepresentativeAt (filledRaw A sign (PacketLabel.root m)) t w at r
      rw [filledRaw_root] at r
      exact ⟨r⟩
    · change RepresentativeAt (filledRaw A sign ⟨j.castSucc, 0⟩) t w at r
      rw [filledRaw_band] at r
      exact ⟨r⟩
  · rw [labelRaw_series symbols A clean hA sign h]
    let ρ : Reading (sourceAtlas symbols A) sign x.1 := Reading.chosen t w
    refine ⟨⟨⟨ρ, Reading.chosen_single t w⟩, ⟨mem_iInter₂.mpr fun a ha => ?_, ?_⟩, rfl⟩⟩
    · exact Reading.mem_chosen (old a (coverSet_read symbols A clean hA ha))
    · change zeroJacobian symbols A sign x.1 ρ w ≠ 0
      have eq (r : Fin q) := old _ (coverSet_equation symbols A clean hA sign x r)
      rw [zeroJacobian_congr symbols A (ρ := ρ) (ρ' := .full t) rfl
        (fun r => Reading.mem_chosen (At := sourceAtlas symbols A) (s := .equation r) (eq r))
        fun r => Reading.mem_full (At := sourceAtlas symbols A) (s := .equation r) (eq r).some]
      exact regular

/-! ### Over a sheet of the graph -/

variable {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- A pulled function has a representative over a sheet where the old one has one. -/
theorem pullback_covered {H : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)} {L : G.Lift}
    {y : ComplexSpace (n + k)} (s : VectorRepresentativeAt H L y)
    (h : Nonempty (RepresentativeAt f (G.erase L) (H.graphInput s.representative y))) :
    Nonempty (RepresentativeAt (H.pullback G.erase f) L y) := by
  obtain ⟨r⟩ := h
  exact ⟨⟨⟨s.representative, r.representative, r.same_lift.trans (congrArg G.erase s.same_lift.symm)⟩, ⟨s.contains, r.contains⟩, s.same_lift⟩⟩

/-- The old raw functions of a label have representatives over a sheet, at a regular point.
Source: `04-calculus.tex:46–57,95–127,905–977`. -/
def SheetCovered (sign : Bool) (x : PacketLabel m) (L : G.Lift) (y : ComplexSpace (n + k)) : Prop :=
  ∃ s : VectorRepresentativeAt (G.atDepth sign x.1) L y,
    (∀ a ∈ coverSet symbols A clean hA sign x, Nonempty (RepresentativeAt ((sourceAtlas symbols A a.1).raw sign ⟨x.1, a.2⟩)
      (G.erase L) ((G.atDepth sign x.1).graphInput s.representative y))) ∧
    zeroJacobian symbols A sign x.1 (.full (G.erase L)) ((G.atDepth sign x.1).graphInput s.representative y) ≠ 0

/-- A raw function of the solved core has a representative over a covered sheet.
Source: `04-calculus.tex:46–57,95–109,905–1004,1068–1105`. -/
theorem solvedRaw_covered {sign : Bool} {x : PacketLabel m} {L : G.Lift} {y : ComplexSpace (n + k)}
    (h : SheetCovered symbols A clean hA sign x L y) :
    Nonempty (RepresentativeAt ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) L y) := by
  obtain ⟨s, old, regular⟩ := h
  exact pullback_covered s (labelRaw_covered symbols A clean hA sign x old regular)

#print axioms labelRaw_covered
#print axioms solvedRaw_covered

end Hilbert16.CleanRoom.Series
