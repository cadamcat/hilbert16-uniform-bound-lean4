import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedSupport
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.EliminationNumerics.MonomialTools
import Hilbert16.EliminationNumerics.Monomials
/-! # Independence of retained scales from an inserted free input

Each dependent retained row has zero coefficients on the other
nodes. The free projection at the inserted coordinate is absent.
Descending the triangular rows therefore recovers all retained
scales without that input.
Source: `02-flags.tex:94–130`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {kept : Set (Fin k)} {S : Set ℕ}

def ClosedRows (F : FlagSignature m k) (S : Set ℕ) (kept : Set (Fin k)) : Prop :=
  (∀ j, (F.freeNode j).val ∈ S → j ∈ kept) ∧ ∀ i : Fin m, i.val ∈ S → i ∉ range F.freeNode →
    ∀ l, F.coefficient i l ≠ 0 → l.val ∈ S

theorem Retention.closed_rows (p : Retention X I) :
    ClosedRows I.F (retainedNodes p.node) (range p.free) := by
  constructor
  · rintro j ⟨i, hi⟩
    have eq : p.node i = I.F.freeNode j := Fin.ext hi
    by_cases mem : i ∈ range X.F.freeNode
    · obtain ⟨l, rfl⟩ := mem
      exact ⟨l, I.F.freeNode.injective ((p.freeNode l).symm.trans eq)⟩
    exact (p.dependent _ mem ⟨j, eq.symm⟩).elim
  · rintro i ⟨l, hl⟩ dep t edge
    have eq : p.node l = i := Fin.ext hl
    subst i
    have old : l ∉ range X.F.freeNode := by
      rintro ⟨u, rfl⟩
      exact dep ⟨p.free u, (p.freeNode u).symm⟩
    by_contra absent
    apply edge
    apply p.unused l old
    rintro ⟨u, rfl⟩
    exact absent ⟨u, rfl⟩

def UnusedInputs (Y : Fin (d + 1) → RealPacketField Tag F n b) (kept : Set (Fin k)) : Prop :=
  (∀ i, UnusedFree kept (Y 0).core.realDomain (Y i).value) ∧
  ∀ i, i ∉ range F.freeNode →
    UnusedFree kept (Y 0).core.realDomain (fun x => (Y 0).core.realBackgroundFunction x i)

theorem UnusedInputs.retained_scale (h : UnusedInputs Y kept) (closed : ClosedRows F S kept)
    (i : Fin m) (keep : i.val ∈ S) :
    UnusedFree kept (Y 0).core.realDomain (fun x => (Y 0).scale x i) := by
  intro x hx y hy pair
  let C := (Y 0).core
  have pos (x) (hx : x ∈ C.realDomain) (l : Fin m) : 0 < C.realScaleFunction x l := by
    rw [C.realScale_identity x hx]; exact Real.exp_pos _
  have claim : ∀ l : Fin m, i ≤ l → l.val ∈ S →
      C.realScaleFunction x l = C.realScaleFunction y l := by
    apply downward_induction i (fun l => l.val ∈ S →
      C.realScaleFunction x l = C.realScaleFunction y l)
    intro l _ ih hl
    by_cases free : l ∈ range F.freeNode
    · obtain ⟨u, rfl⟩ := free
      rw [Target.independent C x hx, Target.independent C y hy]
      exact pair.free u (closed.1 u hl)
    have sum : (∑ t, F.coefficient l t * C.realScaleFunction x t) =
        ∑ t, F.coefficient l t * C.realScaleFunction y t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases zero : F.coefficient l t = 0
      · rw [zero, zero_mul, zero_mul]
      rw [ih t (lt_of_not_ge (fun le => zero (F.triangular l t le))) (closed.2 l hl free t zero)]
    have eq : Real.log (C.realScaleFunction x l) = Real.log (C.realScaleFunction y l) := by
      rw [Target.dependent C x hx l free, Target.dependent C y hy l free, sum]
      exact congrArg (_ + ·) (h.2 l free _ hx _ hy pair)
    exact Real.log_injOn_pos (pos _ hx _) (pos _ hy _) eq
  change (Y 0).scale x i = (Y 0).scale y i
  rw [RealPacketField.scale_eq_real _ _ hx, RealPacketField.scale_eq_real _ _ hy]
  exact claim i le_rfl keep

#print axioms Retention.closed_rows
#print axioms UnusedInputs.retained_scale

end Hilbert16.CleanRoom
