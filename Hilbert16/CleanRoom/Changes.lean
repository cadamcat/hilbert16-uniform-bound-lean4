import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-!
# Finite coordinate replacements

A coordinate replacement specifies the instructions to be carried out
on a chart. The replaced variable is the last ordinary input, after an
affine change if needed. The newly introduced variable is appended
passively and moved in front of the consumed one before solving.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

namespace PacketFormula

def pow (f : PacketFormula d n m k) : ℕ → PacketFormula d n m k
  | 0 => .const 1
  | j + 1 => .mul (pow f j) f

/-- The ordinary inputs on which an affine remainder depends.
Source: `05-elimination.tex:103–115`. -/
def logSupport (a : Space n) : Finset (Fin n) :=
  letI := Classical.decPred fun j => a j ≠ 0
  Finset.univ.filter fun j => a j ≠ 0

theorem mem_logSupport {a : Space n} {j : Fin n} : j ∈ logSupport a ↔ a j ≠ 0 := by
  simp [logSupport]

/-- These inputs in their order. An input with coefficient zero is not an
argument, so the operation is unchanged when the chart receives more inputs. -/
def logInputs (a : Space n) : Fin (logSupport a).card ↪o Fin n := (logSupport a).orderEmbOfFin rfl

theorem logInputs_range (a : Space n) (j : Fin n) : j ∈ Set.range (logInputs a) ↔ a j ≠ 0 := by
  rw [logInputs, Finset.range_orderEmbOfFin, Finset.mem_coe, mem_logSupport]

/-- A sum of terms which vanish with the coefficient is read on the arguments. -/
theorem sum_logInputs {R : Type*} [AddCommMonoid R] (a : Space n) (f : Fin n → R)
    (zero : ∀ j, a j = 0 → f j = 0) : ∑ j, f (logInputs a j) = ∑ j, f j := by
  have image : Finset.univ.map (logInputs a).toEmbedding = logSupport a := by
    ext j
    rw [mem_logSupport, ← logInputs_range]
    simp
  have reduce : ∑ j ∈ logSupport a, f j = ∑ j, f j :=
    Finset.sum_subset (Finset.subset_univ _) fun j _ out =>
      zero j (not_not.mp fun ne => out (mem_logSupport.mpr ne))
  have mapped := Finset.sum_map Finset.univ (logInputs a).toEmbedding f
  rw [image] at mapped
  exact mapped.symm.trans reduce

/-- A bounded affine remainder in the exponent, as an operation on the inputs
on which it depends. Source: `05-elimination.tex:103–115,138–155,598–605`. -/
def logUnit (c : ℝ) (a : Space n) : PacketFormula d n m k :=
  .analytic (logSupport a).card
    (fun t => Complex.exp (-((c : ℂ) + ∑ j, (a (logInputs a j) : ℂ) * t j))) Set.univ
    (fun j => .ordinary (logInputs a j))

/-- Any ordered list of the same inputs gives the same operation. -/
theorem logUnit_of_inputs (c : ℝ) (a : Space n) {s : ℕ} (f : Fin s ↪o Fin n)
    (range : ∀ j, j ∈ Set.range f ↔ a j ≠ 0) :
    (logUnit c a : PacketFormula d n m k) =
      .analytic s (fun t => Complex.exp (-((c : ℂ) + ∑ j, (a (f j) : ℂ) * t j))) Set.univ
        (fun j => .ordinary (f j)) := by
  have image : Finset.univ.map f.toEmbedding = logSupport a := by
    ext j
    rw [mem_logSupport, ← range]
    simp
  have size : (logSupport a).card = s := by rw [← image, Finset.card_map, Finset.card_fin]
  subst size
  have same : f = logInputs a := by
    refine Finset.orderEmbOfFin_unique' rfl fun j => ?_
    rw [mem_logSupport, ← range]
    exact ⟨j, rfl⟩
  rw [same]
  rfl

def diff (f g : PacketFormula d n m k) : PacketFormula d n m k :=
  .add f (.mul (.const (-1)) g)

end PacketFormula

/-- The order and unit of a width, in the coordinates before the
replacement. Source: `05-elimination.tex:51–55,240–241,405–406`. -/
structure Width (d n m k : ℕ) where
  exponent : Space m
  strict : 0 < exponentOfCoordinates m exponent
  unit : PacketFormula d n m k

def Width.formula (w : Width d n m k) : PacketFormula d n m k :=
  .mul w.unit (.monomial w.exponent)

/-- A thickness floor belongs to the old chart, where the physical
width coordinate is still independent. Source: `05-elimination.tex:345–352,917–926`. -/
structure ThicknessFloor (d n m k : ℕ) where
  width : Width d (n + 1) m k
  power : ℕ
  positive : 0 < power

/-- The two possibilities for a single residual. Its index is on the
chart on which the old variable has been consumed.
Source: `05-elimination.tex:100–117,138–155`. -/
inductive Residual (n k : ℕ) where
  | bounded (i : Fin n)
  | free (i : Fin k)

def Residual.index : Residual n k → Fin (n + k)
  | .bounded i => Fin.castAdd k i
  | .free i => Fin.natAdd n i

/-- A promotion uses one residual and a current monomial times the
exponential of a bounded log remainder. Source: `05-elimination.tex:100–118`. -/
structure Promotion (n m k : ℕ) where
  exponent : Space m
  strict : 0 < exponentOfCoordinates m exponent
  sign : Bool
  remainder : Space (n + 1)
  constant : ℝ
  residual : Residual n k

def Promotion.width (p : Promotion n m k) : Width d (n + 1) m k :=
  ⟨p.exponent, p.strict, .logUnit p.constant p.remainder⟩

/-- A relative Taylor correction multiplies the old monomial by a
regular unit with limiting germ one. The exponent is unchanged.
Source: `05-elimination.tex:295–308,451–462`. -/
def Width.corrected (w : Width d n m k) (v : Option (PacketFormula d n m k)) : Width d n m k :=
  match v with
  | none => w
  | some unit => {w with unit := .mul w.unit unit}

namespace Replacement

def swap (n : ℕ) : Space (n + 2) ≃L[ℝ] Space (n + 2) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (n + 2) => ℝ)
    (Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc)

/-- The fresh slot in the independent coordinates `(y,u,w)`. -/
def fresh (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc

/-- The old width has been absorbed into the last slot of the initial
tuple. The only occurrence of the fresh coordinate is the final
factor. Source: `05-elimination.tex:256–262,345–352,917–926`. -/
def widthEquation (d n m k power : ℕ) : PacketFormula (d + 1) (n + 2) m k :=
  .diff (.ordinary (Fin.last (n + 1)))
    (.mul ((PacketFormula.base (Fin.last d)).pow power) (.ordinary (fresh n)))

def regularEquation (d n m k : ℕ) : PacketFormula (d + 1) (n + 2) m k :=
  .diff (.ordinary (fresh n)) (.base (Fin.last d))

/-- Compute the operand while the new coordinate is absent. The
subsequent equation uses only its indexed pullback. The implicit step
selects the very last scalar, the result of that equation.
Source: `05-elimination.tex:254–262,710–724,917–926`. -/
def withFresh (b : Space n) (w u : Space 1) (operand : PacketFormula d (n + 1) m k)
    (equation : PacketFormula (d + 1) (n + 2) m k) : List Instruction :=
  [.absorb operand, .passive u, .affine (Fin.append (Fin.append b w) u)
    (Fin.append (Fin.append b u) w) (swap n), .absorb equation,
    .solve (Fin.append b u) w (fun _ => Fin.last (d + 1))]

def thickness (b : Space n) (u : Space 1) (R : ThicknessFloor d n m k) : List Instruction :=
  withFresh b 0 u R.width.formula (widthEquation d n m k R.power)

def regular (b : Space n) (z w : Space 1) (f : PacketFormula d (n + 1) m k) : List Instruction :=
  withFresh b z w f (regularEquation d n m k)

def promotion (d : ℕ) (b : Space n) (p : Promotion n m k)
    (v : Option (PacketFormula d (n + 1) m k)) : List Instruction :=
  let w : Width d (n + 1) m k := p.width.corrected v
  let eq : PacketFormula (d + 1) (n + 1) m k :=
    .diff (.ordinary (Fin.last n)) (.mul (.const (lateralSign p.sign)) (.base (Fin.last d)))
  [.absorb w.formula, .absorb eq, .solve b (0 : Space 1) (fun _ => Fin.last (d + 1))]

/-- At the substitution the stored width is independent of every
value inserted into the passive slot. This includes base expressions
of the previous chart. Source: `05-elimination.tex:917–926`. -/
theorem passive_width {T : Type} {F : FlagSignature m k} {b : Space (n + 1)}
    (Y : Fin (d + 1) → RealPacketField T F (n + 1) b)
    (r : Space 1) (values : ℕ → Space 1) (lim : Filter.Tendsto values Filter.atTop (nhds r))
    (ok : ((Move.passive b r values lim).calculate Y).isSome)
    (x : Space ((n + 1) + k)) (u v : Space 1) (i : Fin (d + 1))
    (hu : passiveInputInsert (n + 1) 1 k x u ∈
      ((Move.passive b r values lim).slots Y ok i).core.realDomain)
    (hv : passiveInputInsert (n + 1) 1 k x v ∈
      ((Move.passive b r values lim).slots Y ok i).core.realDomain) :
    ((Move.passive b r values lim).slots Y ok i).value (passiveInputInsert (n + 1) 1 k x u) =
      ((Move.passive b r values lim).slots Y ok i).value (passiveInputInsert (n + 1) 1 k x v) := by
  let M := Move.passive b r values lim
  rw [(M.actual Y ok i hu).2, (M.actual Y ok i hv).2]
  simp [M, Move.input]

/-- Adjoin a whole independent unknown block, form the finite
positive slots used by its equations, and solve the square system
once. Intermediate scalar stores can use all earlier operands.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:49–55,
264–269,319–328,528–573`. -/
def system {q s : ℕ} (d : ℕ) (b : Space n) (root : Space q)
    (fs : ∀ j : Fin s, PacketFormula (d+j.val+1) (n+q) m k)
    (idx : Fin q → Fin (d+s+1)) : List Instruction :=
  .passive root :: ((List.ofFn fun j => Instruction.absorb (fs j)) ++ [.solve b root idx])

theorem system_one_solve {q s : ℕ} (d : ℕ) (b : Space n) (root : Space q)
    (fs : ∀ j : Fin s, PacketFormula (d+j.val+1) (n+q) m k)
    (idx : Fin q → Fin (d+s+1)) :
    (system d b root fs idx).getLast? = some (.solve b root idx) := by
  have last (a : Instruction) (xs : List Instruction) :
      (a :: (xs ++ [.solve b root idx])).getLast? = some (.solve b root idx) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => exact ih x
  exact last (.passive root) (List.ofFn fun j => Instruction.absorb (fs j))

#print axioms system_one_solve

end Replacement

/-- A structural list with the individual scaling and thickness
instructions. Values and subsequences add no coordinate change.
Source: `05-elimination.tex:48–58,233–241,660–673,710–728,750–766`. -/
inductive Change (m k : ℕ) where
  | store {d n : ℕ} (f : PacketFormula d n m k)
  | narrow {n : ℕ} (ordinary : Set (Space n)) (free : Set (Space k))
  | select
  | adjust
  | affine {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
  | regular {d n : ℕ} (b : Space n) (z w : Space 1) (f : PacketFormula d (n + 1) m k)
  | block {n q s : ℕ} (d : ℕ) (b : Space n) (root : Space q)
      (fs : ∀ j : Fin s, PacketFormula (d+j.val+1) (n+q) m k)
      (idx : Fin q → Fin (d+s+1))
  | scaling {n : ℕ} (d : ℕ) (b : Space n) (u : Space 1) (ν : Space m)
      (strict : 0 < exponentOfCoordinates m ν) (multiplicity : ℕ) (pos : 0 < multiplicity)
      (correction : Option (PacketFormula d (n + 1) m k))
  | thickness {d n : ℕ} (b : Space n) (u : Space 1) (r : ThicknessFloor d n m k)
  | promotion {n : ℕ} (d : ℕ) (b : Space n) (p : Promotion n m k)
      (correction : Option (PacketFormula d (n + 1) m k))
  | restrict (n : ℕ)

/-- For a visible center of order `2L`, `ν` is the exponent of `s`,
so the center exponent is `2L • ν`. Source: `05-elimination.tex:750–766`. -/
def Change.instructions : Change m k → List Instruction
  | .store f => [.absorb f]
  | .select => [.select]
  | .narrow U W => [.narrow U W]
  | .adjust => [.adjust]
  | .affine b c L => [.affine b c L]
  | .regular b z w f => Replacement.regular b z w f
  | .block d b root fs idx => Replacement.system d b root fs idx
  | .scaling (n := n) d b u ν strict _ _ v =>
      let w : Width d (n + 1) m k := ⟨ν, strict, .const 1⟩
      Replacement.thickness b u ⟨w.corrected v, 1, Nat.one_pos⟩
  | .thickness b u r => Replacement.thickness b u r
  | .promotion d b p v => Replacement.promotion d b p v
  | .restrict n => [.restrict n]

#print axioms Replacement.passive_width
#print axioms Change.instructions

end Hilbert16.CleanRoom
