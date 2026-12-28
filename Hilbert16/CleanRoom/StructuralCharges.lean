import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratedFactor
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PrefixResidual
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The width factors of a chronological prefix

A paired operation has the same width exponent as its
predecessor, even for an ordinary scaling replayed as a
thickness. The initial operation uses the prescribed ambient
width. Both kinds therefore pay for their derivative rows.
Source: `05-elimination.tex:118–131,254–269,283–317,419–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.inventory_cases {m k : ℕ} {F : FlagSignature m k} {a : Space m}
    {ps : List Instruction} {steps : List (Change m k)} (h : a ∈ inventory F ps steps) :
    (∃ c ∈ steps, a ∈ widthCosts F c) ∨ a ∈ scan F ps (steps.flatMap Change.instructions) := by
  induction steps generalizing ps with
  | nil => cases h
  | cons c cs ih =>
    rw [inventory, change, List.mem_append, List.mem_append] at h
    rw [List.flatMap_cons, scan_append, List.mem_append]
    rcases h with (width | here) | rest
    · exact .inl ⟨_, List.mem_cons_self, width⟩
    · exact .inr (.inl here)
    rcases ih rest with ⟨d, hd, width⟩ | last
    · exact .inl ⟨_, List.mem_cons_of_mem _ hd, width⟩
    · exact .inr (.inr last)

namespace LiftRequest

variable {T : Type} {m n k e r t order M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {powers : Powers}

def chargedShape (R : LiftRequest X I L) : Shape M K → Prop
  | .scaling _ _ γ _ | .thickness _ _ γ _ => R.generatedFactor γ
  | .promotion _ p => R.generatedFactor p.exponent
  | _ => True

private theorem lift_shape {M' K' : ℕ} (same : M = M') {s : Shape M K} {u : Shape M' K'}
    (step : Shape.lifted s u) (h : R.chargedShape s) : R.chargedShape u := by
  cases s <;> cases u <;> simp only [Shape.lifted, chargedShape] at step h ⊢ <;>
    first | trivial | exact step.elim | exact h.cast same step.2.1.symm | exact h.cast same step.1.symm

private theorem lift_shapes {xs : List (Shape J.m J.k)} {ys : List (Shape I.m I.k)}
    (pair : List.Forall₂ Shape.lifted xs ys) (start : ∀ s ∈ xs, R.chargedShape s) :
    ∀ s ∈ ys, R.chargedShape s := by
  induction pair with
  | nil => simp
  | cons step _ ih =>
    intro s mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact lift_shape R.augmented.2.2.2.1.current.choose step (start _ List.mem_cons_self)
    exact ih (fun x hx => start _ (List.mem_cons_of_mem _ hx)) _ later

private theorem center_shapes (moderate : R.Moderate powers order) :
    ∀ s ∈ (C.changes.take t).filterMap Change.shape, R.chargedShape s := by
  intro s mem
  obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp mem
  have pay (a : Space J.m) (ha : a ∈ Factors.widthCosts J.F c) : R.generatedFactor a :=
    generatedFactor.old moderate (Factors.width_mem_inventory _ _ (List.mem_of_mem_take hc) ha)
  cases c <;> simp only [Change.shape, Option.some.injEq, reduceCtorEq] at eq <;>
    first | contradiction | (subst s; first | trivial | exact pay _ List.mem_cons_self)

private theorem prescribed_exponent {d d' l l' : ℕ} {w : Width d l M K} {v : Width d' l' M K}
    (hd : d' = d) (hl : l' = l) (eq : HEq w v) : v.exponent = w.exponent := by
  subst d' l'
  rw [eq_of_heq eq]

private theorem initial_shapes (calculus : Packages.FormulaPacketClosure source)
    (s : ℕ) {perm : List (Change I.m I.k)} (reorder : R.mode.reorder perm) :
    ∀ u ∈ (R.mode.withStored s :: perm).filterMap Change.shape, R.chargedShape u := by
  have link := R.prescribed
  cases mode : R.mode with
  | thickness b u floor =>
    rw [mode, Transverse.matchesWidth] at link
    rw [mode, Transverse.reorder] at reorder
    obtain ⟨Q, _, _, rfl⟩ := reorder
    have eq := prescribed_exponent link.1 link.2.1 link.2.2.2
    intro x hx
    simp only [Transverse.withStored, List.filterMap_cons, Change.shape, List.filterMap_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · change R.generatedFactor floor.width.exponent
      rw [eq]
      exact generatedFactor.opening R calculus
    trivial
  | promotion d b p i =>
    rw [mode, Transverse.matchesWidth] at link
    rw [mode, Transverse.reorder] at reorder
    subst perm
    have eq := prescribed_exponent link.1 link.2.1 link.2.2.2
    intro x hx
    have eqx : x = .promotion b p := List.mem_singleton.mp hx
    subst x
    change R.generatedFactor (p.width (d := d)).exponent
    rw [eq]
    exact generatedFactor.opening R calculus

theorem orderedThrough.width_factor (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers order) (ordered : R.orderedThrough V t)
    {c : Change I.m I.k} (mem : c ∈ V.changes) {a : Space I.m}
    (seen : a ∈ Factors.widthCosts I.F c) : R.generatedFactor a := by
  obtain ⟨s, perm, rest, reorder, split, pair⟩ := ordered.split_shape
  have shapes : ∀ u ∈ V.shape, R.chargedShape u := by
    rw [split]
    intro u hu
    exact (List.mem_append.mp hu).elim (initial_shapes calculus s reorder u)
      (lift_shapes pair (center_shapes moderate) u)
  have pay (u : Shape I.m I.k) (eq : c.shape = some u) : R.chargedShape u :=
    shapes u (List.mem_filterMap.mpr ⟨c, mem, eq⟩)
  cases c <;> simp only [Factors.widthCosts, List.not_mem_nil] at seen <;>
    first | contradiction | exact generatedFactor.width (pay _ rfl) seen

theorem orderedThrough.width_charge (calculus : Packages.FormulaPacketClosure source)
    (moderate : R.Moderate powers order) (ordered : R.orderedThrough V t)
    {c : Change I.m I.k} (mem : c ∈ V.changes) {a : Space I.m}
    (seen : a ∈ Factors.widthCosts I.F c) : R.centerCharge a :=
  (ordered.width_factor calculus moderate mem seen).1

#print axioms Factors.inventory_cases
#print axioms orderedThrough.width_charge
#print axioms orderedThrough.width_factor

end LiftRequest
end Hilbert16.CleanRoom
