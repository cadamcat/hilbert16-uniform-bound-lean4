import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonPositions
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.TrialBlock
/-! # The chronological comparisons on a chosen free slice

The final comparison, the two positions of each structural step, and
its independent implicit trial are tested with the same free inputs held
at their values at the selected hit. The powers are indexed by position.
Source: `05-elimination.tex:403–435,495–506,528–588`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r kF : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- Compare the selected vector on an independent trial ball,
using the same order of the final unknown block on both charts.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:319–332,528–573`. -/
def compareTrialSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (l l' : ℕ) {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (_new : I.Earlier W) (suffix : W.Earlier E) (p : CommonInputs U W R.mode.fresh)
    (du : U.n = l+q) (dw : W.n = l'+q) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ (∀ j, p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j)) ∧
    CloseOn (V.hitAt W suffix) (V.hitScale ρ) power order accuracy
      (fun a => {x | let y := V.freezeAtSel fr W (V.hitAt W suffix a) x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => W.equations idx' hw (V.freezeAtSel fr W (V.hitAt W suffix a) x))
      (fun a x => U.equations idx hu (p.project (V.freezeAtSel fr W (V.hitAt W suffix a) x)))

/-- Compare every structural prefix and the independent trials of
every implicit step. The exponents of the comparison balls and tubes
are indexed by structural position.
Source: `05-elimination.tex:403–435,528–588`. -/
def ComparisonsSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (ρ : ℕ → ℝ) (N trial : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  R.Chronological V ∧
  R.compareAtSel fr V D E ρ (N C.shape.length) order accuracy ∧
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    let a := C.structuralIndex i
    ∃ j < V.changes.length, V.structuralIndex j + C.shape.length = a + V.shape.length ∧
      (∃ d, V.changes[j]? = some d ∧ d.shape.isSome) ∧
      R.compareAtSel fr V (C.stage i) (V.stage j) ρ (N a) order accuracy ∧
      R.compareAtSel fr V (C.stage (i + 1)) (V.stage (j + 1)) ρ (N (a + 1)) order accuracy ∧
      ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
        D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d'+1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          R.compareTrialSel fr V (D.atStep (C.boundary (i + 1) - 1))
            (E.atStep (V.boundary (j + 1) - 1)) ρ (trial a) order accuracy l l' idx idx'

variable {U W : Endpoint source} {V : Segment X I E} {M : Layout V e r}
  {fr : Fin kF → Fin X.k} {pw order prec acc : ℕ}

variable {R}

theorem compareAtSel.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.compareAtSel fr V U W R.ambientReferenceTransverse pw order prec) (high : acc ≤ prec) :
    R.compareAtSel fr V U W R.ambientReferenceWidth (R.mode.power * pw) order acc := by
  obtain ⟨old, new, tail, p, proj, retain, lower, near⟩ := cmp
  exact ⟨old, new, tail, p, proj, retain, lower, near.in_width calculus keep high⟩

theorem compareTrialSel.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {q d d' l l' : ℕ} {idx : Fin q → Fin (d+1)} {idx' : Fin q → Fin (d'+1)}
    (cmp : R.compareTrialSel fr V U W R.ambientReferenceTransverse pw order prec l l' idx idx')
    (high : acc ≤ prec) :
    R.compareTrialSel fr V U W R.ambientReferenceWidth (R.mode.power * pw) order acc l l' idx idx' := by
  obtain ⟨new, tail, p, du, dw, hu, hw, retain, last, near⟩ := cmp
  exact ⟨new, tail, p, du, dw, hu, hw, retain, last, near.in_width calculus keep high⟩

theorem ComparisonsSel.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {N trial : ℕ → ℕ}
    (cmp : R.ComparisonsSel fr V R.ambientReferenceTransverse N trial order prec) (high : acc ≤ prec) :
    R.ComparisonsSel fr V R.ambientReferenceWidth (fun i => R.mode.power * N i)
      (fun i => R.mode.power * trial i) order acc := by
  obtain ⟨ordered, last, each⟩ := cmp
  refine ⟨ordered, last.in_width calculus keep high, ?_⟩
  intro i hi c hc active
  obtain ⟨j, hj, offset, target, before, after, solve⟩ := each i hi c hc active
  refine ⟨j, hj, offset, target, before.in_width calculus keep high, after.in_width calculus keep high, ?_⟩
  intro l q d b v idx read
  obtain ⟨l', d', b', idx', entry, test⟩ := solve l q d b v idx read
  exact ⟨l', d', b', idx', entry, test.in_width calculus keep high⟩

#print axioms compareAtSel.in_width
#print axioms compareTrialSel.in_width
#print axioms ComparisonsSel.in_width

end Hilbert16.CleanRoom.LiftRequest
