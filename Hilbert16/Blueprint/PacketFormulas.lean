import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Finite formulas in actual packet representatives

Every independent derivative is evaluated on local ambient representatives.
This retains the extracted exponential factors in differentiated transitions
and keeps ambient derivatives separate from derivatives of a test path.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Atoms retain their packet, band, lateral determination and cutoff rule. -/
inductive PacketAtom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) where
  | raw (sign : Bool) (label : PacketLabel m)
  | backgroundRaw (node : Fin m) (sign : Bool) (label : PacketLabel m)
  | background (sign : Bool) (band node : Fin m)
  | logarithm (sign : Bool) (band node : Fin m)
  | cutoff (c : C.Cutoff)

namespace PacketAtom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def function : PacketAtom C → LiftedFunction Tag (n + k)
  | .raw sign α => C.raw sign α
  | .backgroundRaw l sign α => (C.backgroundAtlas l).raw sign α
  | .background sign j l => C.background sign j l
  | .logarithm sign j l => C.logarithm sign j l
  | .cutoff c => C.cutoff c

def evaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    LiftedEvaluation a.function
      (match a with
       | .raw sign α => E.domain sign α
       | .backgroundRaw l sign α => E.backgroundRawDomain l sign α
       | .background sign j _ => (T.geometry.room sign j).domain
       | .logarithm sign j _ => (T.geometry.room sign j).domain
       | .cutoff c => E.cutoffDomain c) T.input :=
  match a with
  | .raw sign α => E.raw sign α
  | .backgroundRaw l sign α => E.backgroundRaw l sign α
  | .background sign j l => E.background sign j l
  | .logarithm sign j l => E.logarithm sign j l
  | .cutoff c => E.cutoff c

def domain {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) : PacketAtom C → Set ℂ
  | .raw sign α => E.domain sign α
  | .backgroundRaw l sign α => E.backgroundRawDomain l sign α
  | .background sign j _ => (T.geometry.room sign j).domain
  | .logarithm sign j _ => (T.geometry.room sign j).domain
  | .cutoff c => E.cutoffDomain c

end PacketAtom

/-- Finite ambient formulas, including independent derivatives. -/
inductive PacketFormula {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) where
  | constant (c : ℂ)
  | coordinate (j : Fin (n + k))
  | atom (a : PacketAtom C)
  | add (f g : PacketFormula C)
  | mul (f g : PacketFormula C)
  | inv (f : PacketFormula C)
  | exp (f : PacketFormula C)
  | differentiate (slot : ComplexDerivativeSlot (n + k)) (f : PacketFormula C)

namespace PacketFormula

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def atoms : PacketFormula C → List (PacketAtom C)
  | .constant _ => []
  | .coordinate _ => []
  | .atom a => [a]
  | .add f g => f.atoms ++ g.atoms
  | .mul f g => f.atoms ++ g.atoms
  | .inv f => f.atoms
  | .exp f => f.atoms
  | .differentiate _ f => f.atoms

def eval (v : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    PacketFormula C → ComplexSpace (n + k) → ℂ
  | .constant c => fun _ => c
  | .coordinate j => fun x => x j
  | .atom a => v a
  | .add f g => fun x => eval v f x + eval v g x
  | .mul f g => fun x => eval v f x * eval v g x
  | .inv f => fun x => (eval v f x)⁻¹
  | .exp f => fun x => Complex.exp (eval v f x)
  | .differentiate slot f => complexIndependentJet [slot] (eval v f)

/-- Every divisor is retained as an actual nonzero restriction. -/
def RegularAt (v : PacketAtom C → ComplexSpace (n + k) → ℂ) :
    PacketFormula C → ComplexSpace (n + k) → Prop
  | .constant _ => fun _ => True
  | .coordinate _ => fun _ => True
  | .atom _ => fun _ => True
  | .add f g => fun x => f.RegularAt v x ∧ g.RegularAt v x
  | .mul f g => fun x => f.RegularAt v x ∧ g.RegularAt v x
  | .inv f => fun x => f.RegularAt v x ∧ f.eval v x ≠ 0
  | .exp f => f.RegularAt v
  | .differentiate _ f => f.RegularAt v

def neg (f : PacketFormula C) : PacketFormula C := .mul (.constant (-1)) f

def sub (f g : PacketFormula C) : PacketFormula C := .add f g.neg

def sum (fs : List (PacketFormula C)) : PacketFormula C :=
  fs.foldr PacketFormula.add (.constant 0)

/-- Every rate is evaluated at the current band's background. -/
def normalization (sign : Bool) (j : Fin m) (ν : Space m) : PacketFormula C :=
  .exp (sum (List.ofFn (fun i : Fin m =>
    .mul (.constant (ν i : ℂ)) (.exp (.atom (.logarithm sign j i))))))

/-- The complete transition remainder, before taking independent derivatives. -/
def transition (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) : PacketFormula C :=
  sub (.atom (.raw sign ⟨j.castSucc, α⟩))
    (sum (terms.map (fun a : ℝ => .mul
      (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom (.raw sign (PacketLabel.child j α a))))))

/-- Positive background transitions retain the zero child as the next band. -/
def backgroundTransition (l : Fin m) (sign : Bool) (j : Fin m)
    (terms : List ℝ) : PacketFormula C :=
  sub (.atom (.background sign j l))
    (sum (terms.map (fun a : ℝ => .mul
      (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom (.backgroundRaw l sign (PacketLabel.child j 0 a))))))

/-- The transition remainder of a background-tree label at an arbitrary
prefix. The extracted factor uses the current band's rate. -/
def backgroundLabelTransition (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
    (terms : List ℝ) : PacketFormula C :=
  sub (.atom (.backgroundRaw l sign ⟨j.castSucc, α⟩))
    (sum (terms.map (fun a : ℝ => .mul
      (.exp (.mul (.constant (-(a : ℂ))) (.exp (.atom (.logarithm sign j j)))))
      (.atom (.backgroundRaw l sign (PacketLabel.child j α a))))))

end PacketFormula

/-- All jets are those of the stated formula in a common local ambient
representative. Local representatives may shrink separately at every point.
Source: 04-calculus.tex:101–109; 11-counting.tex:551–608. -/
structure FormulaEvaluation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (f : PacketFormula C)
    (D : Set ℂ) where
  atom_domains : ∀ a ∈ f.atoms, D ⊆ a.domain E
  jet : List (ComplexDerivativeSlot (n + k)) → ℂ → ℂ
  local_formula : ∀ z ∈ D,
    ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
      IsOpen W ∧ T.input z ∈ W ∧
      (∀ a ∈ f.atoms, ∃ r : a.function.Representative,
        a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
          Set.EqOn (v a) (a.function.value r) W) ∧
      (∀ x ∈ W, f.RegularAt v x) ∧
      ∀ word, jet word z = complexIndependentJet word (f.eval v) (T.input z)

/-- A formula evaluation on a set is one on every smaller set.
See 04-calculus.tex:95–100,223–241. -/
def FormulaEvaluation.restrict {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D D' : Set ℂ} (V : FormulaEvaluation E f D) (h : D' ⊆ D) : FormulaEvaluation E f D' where
  atom_domains := fun a ha => h.trans (V.atom_domains a ha)
  jet := V.jet
  local_formula := fun z hz => V.local_formula z (h hz)

end Hilbert16.Blueprint
