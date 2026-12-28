import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.Retest.PrefixSupport
/-!
# Comparing chronological calculations at common independent inputs

Positions are selected by actual structural changes. In a thickness
lift the new explicit parameter is omitted in the projection to the
center. Every other independent coordinate is retained. The comparisons
of the defining equations take place before the corresponding solve.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}

/-- Reverse Taylor polynomial in the independent transverse
coordinate, before substituting the current width.
Source: `05-elimination.tex:264–281`. -/
def PacketFormula.reverseTaylor {d : ℕ} (f : PacketFormula d n m k) (w : Fin n) :
    ℕ → PacketFormula d n m k
  | 0 => .const 0
  | j + 1 => .add (reverseTaylor f w j)
      (.mul (.mul (.const ((j.factorial : ℝ)⁻¹))
        ((PacketFormula.mul (.const (-1)) (.ordinary w)).pow j))
        ((PacketFormula.deriv w)^[j] f))

/-- Work on the independent ambient inputs when storing the reverse
polynomials of all base slots. The successive insertions do not
change any earlier index. Source: `05-elimination.tex:264–281`. -/
def reverseBlock (n d m k depth : ℕ) : List (Change m k) :=
  List.ofFn fun i : Fin d =>
    Change.store ((PacketFormula.base (Fin.castAdd i.val i) :
      PacketFormula (d + i.val) (n + 1) m k).reverseTaylor (Fin.last n) depth)

/-- Lift the indices of the prescribed width across the new stored
jets. None of the new slots enters the width expression.
Source: `05-elimination.tex:254–262,345–352`. -/
def Transverse.withStored (extra : ℕ) : Transverse m k e → Change m k
  | .thickness (d := d) (n := n) b u t =>
      .thickness b u (⟨⟨t.width.exponent, t.width.strict,
        t.width.unit.map (Fin.castAdd extra) id id id⟩, t.power, t.positive⟩ :
        ThicknessFloor (d + extra) n m k)
  | .promotion d b p _ => .promotion (d + extra) b p none

/-- After a thickness substitution the fresh input goes first.
All of the previous unknown blocks then stay last. -/
def Transverse.reorder : Transverse m k e → List (Change m k) → Prop
  | .promotion .., l => l = []
  | .thickness (n := n) b u _, l =>
      ∃ L : Space (n + 1) ≃L[ℝ] Space (n + 1),
        (∀ x i, L x (Fin.castSucc i) = x (Fin.succ i)) ∧
        (∀ x, L x (Fin.last n) = x 0) ∧
        l = [.affine (Fin.append b u) (Fin.cons (u 0) b) L]

/-- The order and scales in each transverse equation are retained.
The equation comparisons below check the actual pullbacks, including
the intermediate variables. Source: `05-elimination.tex:256–269,319–332`. -/
def Shape.lifted {m' k' : ℕ} : Shape m k → Shape m' k' → Prop
  | .block _ u, .block _ u' => HEq u u'
  | .regular _ z w, .regular _ z' w' => z = z' ∧ w = w'
  | .affine (n := n) b c L, .affine (n := n') b' c' L' =>
      ∃ σ : Fin n ↪ Fin n', (∀ i, (σ i).val = (n' - n) + i.val) ∧
        RetainedAffine σ b c L b' c' L'
  | .thickness _ u γ j, .thickness _ u' γ' j' => u = u' ∧ HEq γ γ' ∧ j = j'
  | .scaling _ u γ l, .scaling _ u' γ' l' => u = u' ∧ HEq γ γ' ∧ l = l'
  | .scaling _ u γ _ , .thickness _ u' γ' j' => u = u' ∧ HEq γ γ' ∧ j' = 1
  | .promotion _ p, .promotion _ p' =>
      HEq p.exponent p'.exponent ∧ ∃ hk : k = k', p.retains p' (Fin.cast hk)
  | _, _ => False

/-- Select the common independent coordinates of the two evaluations.
This includes the free scales, with no displacement of the old ones.
Source: `05-elimination.tex:241–245,319–332`. -/
structure CommonInputs (U V : Endpoint source) (extra : ℕ) where
  ordinary : Fin U.n ↪ Fin V.n
  count : V.n = U.n + extra
  base : ∀ i, V.b (ordinary i) = U.b i
  free : V.k = U.k

/-- After the initial reorder, all lower positions retain their
order and every independent free variable keeps its index. -/
def CommonInputs.retains {U V : Endpoint source} {extra : ℕ} (p : CommonInputs U V extra) : Prop :=
  ∀ i, (p.ordinary i).val = extra + i.val

def CommonInputs.project {U V : Endpoint source} {extra : ℕ} (p : CommonInputs U V extra)
    (x : Space (V.n + V.k)) : Space (U.n + U.k) :=
  Fin.append (fun j => x (Fin.castAdd V.k (p.ordinary j)))
    (fun j => x (Fin.natAdd V.n (Fin.cast p.free.symm j)))

/-- A comparison of maps on a power ball for every derivative order
through the requested order, including the values. The same ball is
used for the whole finite request.
Source: `05-elimination.tex:241–245,378–386,425–435`. -/
def CloseOn {N p : ℕ} (a : ℕ → Space N) (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (admitted : ℕ → Set (Space N)) (f g : ℕ → Space N → Space p) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
    ∀ x ∈ ball (a i) (c * ρ i ^ power),
      x ∈ admitted i ∧ ∀ j, j ≤ order →
        ‖iteratedFDeriv ℝ j (fun z => f i z - g i z) x‖ ≤ K * ρ i ^ accuracy

namespace LiftRequest

variable {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E}

/-- Compare the lower inputs and all records by comparing their
whole vector on the augmented start. Center the independent inputs
at the image of the selected final point. The omitted component is
the old transverse variable. Source: `05-elimination.tex:
254–262,319–332,334–345,425–435`. -/
def compareAt (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) : Prop :=
  ∃ (old : J.Earlier U) (new : I.Earlier W) (suffix : W.Earlier E)
    (p : CommonInputs U W R.mode.fresh) (proj : CommonInputs J I 1),
    p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
    CloseOn (V.hitAt W suffix) (V.hitScale ρ) power order accuracy
      (fun a => {x | let y := V.freezeAt W (V.hitAt W suffix a) x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => proj.project (I.inputAt W new (V.freezeAt W (V.hitAt W suffix a) x)))
      (fun a x => J.inputAt U old (p.project (V.freezeAt W (V.hitAt W suffix a) x)))

/-- Compare the selected vector on an independent trial ball,
using the same order of the final unknown block on both charts.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:319–332,528–573`. -/
def compareTrial (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (l l' : ℕ) {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (_new : I.Earlier W) (suffix : W.Earlier E) (p : CommonInputs U W R.mode.fresh)
    (du : U.n = l+q) (dw : W.n = l'+q) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ (∀ j, p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j)) ∧
    CloseOn (V.hitAt W suffix) (V.hitScale ρ) power order accuracy
      (fun a => {x | let y := V.freezeAt W (V.hitAt W suffix a) x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => W.equations idx' hw (V.freezeAt W (V.hitAt W suffix a) x))
      (fun a x => U.equations idx hu (p.project (V.freezeAt W (V.hitAt W suffix a) x)))

/-- The first coordinate change solves for the transverse variable.
Only scalar formula formation and tail selections may precede it.
The other changes follow the old chronological order. -/
def Chronological (V : Segment X I E) : Prop :=
  V.retention = R.retention ∧ V.clock = R.clock ∧
  ∃ (depth : ℕ) (extra perm rest : List (Change I.m I.k)), 0 < depth ∧
    let initial := reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra
    let stored := (initial.filter (fun c => match c with | .store _ => true | _ => false)).length
    V.changes = initial ++ R.mode.withStored stored :: (perm ++ rest) ∧
    (∀ c ∈ extra, match c with | .store _ | .select | .narrow .. => True | _ => False) ∧ R.mode.reorder perm ∧
    List.Forall₂ Shape.lifted C.shape (rest.filterMap Change.shape)

/-- Compare every structural prefix and the independent trials of
every implicit step. The exponents of the comparison balls and tubes
are indexed by structural position, not by Taylor depth.
Source: `05-elimination.tex:403–435,528–588`. -/
def Comparisons (V : Segment X I E) (ρ : ℕ → ℝ) (N trial : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  R.Chronological V ∧
  R.compareAt V D E ρ (N C.shape.length) order accuracy ∧
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    let a := C.structuralIndex i
    ∃ j < V.changes.length, V.structuralIndex j + C.shape.length = a + V.shape.length ∧
      (∃ d, V.changes[j]? = some d ∧ d.shape.isSome) ∧
      R.compareAt V (C.stage i) (V.stage j) ρ (N a) order accuracy ∧
      R.compareAt V (C.stage (i + 1)) (V.stage (j + 1)) ρ (N (a + 1)) order accuracy ∧
      ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
        D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d'+1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          R.compareTrial V (D.atStep (C.boundary (i + 1) - 1))
            (E.atStep (V.boundary (j + 1) - 1)) ρ (trial a) order accuracy l l' idx idx'

end LiftRequest
end Hilbert16.CleanRoom
