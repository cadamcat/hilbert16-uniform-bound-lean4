import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Context formulas on the polynomial frame

Source: 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem contextAtom_injective (A : PacketTuple C s) (p : PacketPolynomial s) :
    Function.Injective (frameContextAtom A p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [frameContextAtom]
  exact Sum.inl.inj (PacketAtom.cutoff.inj h)

/-- Embed a context formula using the context cutoff injection. -/
def frameContextFormula (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketFormula C → PacketFormula (framePolyCore A p)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (frameContextAtom A p a)
  | .add f g => .add (frameContextFormula A p f) (frameContextFormula A p g)
  | .mul f g => .mul (frameContextFormula A p f) (frameContextFormula A p g)
  | .inv f => .inv (frameContextFormula A p f)
  | .exp f => .exp (frameContextFormula A p f)
  | .differentiate slot f => .differentiate slot (frameContextFormula A p f)

private theorem contextFormula_atoms (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula C) :
    (frameContextFormula A p f).atoms = f.atoms.map (frameContextAtom A p) := by
  induction f <;> simp_all [frameContextFormula, PacketFormula.atoms, List.map_append]

private theorem contextFormula_eval (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula C) (v : PacketAtom (framePolyCore A p) → ComplexSpace (n + k) → ℂ) :
    (frameContextFormula A p f).eval v = f.eval (fun a => v (frameContextAtom A p a)) := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg =>
    funext x
    exact congrArg₂ (· + ·) (congrFun ihf x) (congrFun ihg x)
  | mul f g ihf ihg =>
    funext x
    exact congrArg₂ (· * ·) (congrFun ihf x) (congrFun ihg x)
  | inv f ih => funext x; exact congrArg Inv.inv (congrFun ih x)
  | exp f ih => funext x; exact congrArg Complex.exp (congrFun ih x)
  | differentiate slot f ih =>
    change complexIndependentJet [slot] ((frameContextFormula A p f).eval v) = _
    rw [ih]
    rfl

private theorem contextFormula_regularAt (A : PacketTuple C s) (p : PacketPolynomial s)
    (f : PacketFormula C) (v : PacketAtom (framePolyCore A p) → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (frameContextFormula A p f).RegularAt v x ↔
      f.RegularAt (fun a => v (frameContextAtom A p a)) x := by
  induction f with
  | constant _ => rfl
  | coordinate _ => rfl
  | atom _ => rfl
  | add f g ihf ihg => exact and_congr ihf ihg
  | mul f g ihf ihg => exact and_congr ihf ihg
  | inv f ih =>
    change ((frameContextFormula A p f).RegularAt v x ∧
      (frameContextFormula A p f).eval v x ≠ 0) ↔ _
    rw [ih, contextFormula_eval]
    rfl
  | exp f ih => exact ih
  | differentiate slot f ih => exact ih

/-- Context formula embedding commutes with finite sums. -/
theorem frameContextFormula_sum (A : PacketTuple C s) (p : PacketPolynomial s)
    (fs : List (PacketFormula C)) :
    frameContextFormula A p (PacketFormula.sum fs) =
      PacketFormula.sum (fs.map (frameContextFormula A p)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (frameContextFormula A p f).add
      (frameContextFormula A p (PacketFormula.sum fs)) =
      (frameContextFormula A p f).add (PacketFormula.sum (fs.map (frameContextFormula A p)))
    rw [ih]

/-- A background-label transition is the same formula on the polynomial frame. -/
theorem frameContextFormula_backgroundLabelTransition (A : PacketTuple C s) (p : PacketPolynomial s)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    frameContextFormula A p (PacketFormula.backgroundLabelTransition l sign j α terms) =
      PacketFormula.backgroundLabelTransition l sign j α terms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    frameContextFormula, frameContextAtom, frameContextFormula_sum, List.map_map]
  rfl

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) (T : PacketTest F n b O)
  (context : PacketEvaluation C (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e, PacketEvaluation (A.core e)
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e, (source e).lift = context.lift)

local notation "Output" => framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands

/-- Non-raw context formulas retain their local representatives and every actual jet. -/
def frameContextFormulaEvaluation {f : PacketFormula C}
    {fout : PacketFormula (framePolyCore A p)} (heq : frameContextFormula A p f = fout)
    (hn : ∀ a ∈ f.atoms, ∀ sign α, a ≠ .raw sign α) {D : Set ℂ}
    (V : FormulaEvaluation context f D) : FormulaEvaluation Output fout D where
  atom_domains a ha := by
    subst fout
    rw [contextFormula_atoms] at ha
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
    rw [frameContextAtom_domain A p R X O hsrc hXO hRO T context source bands a (hn a hmem)]
    exact V.atom_domains a hmem
  jet := V.jet
  local_formula z hz := by
    subst fout
    obtain ⟨W, v, hW, hzW, hrep, hreg, hjet⟩ := V.local_formula z hz
    let vout := Function.extend (frameContextAtom A p) v (fun _ _ => 0)
    have hv (a : PacketAtom C) : vout (frameContextAtom A p a) = v a :=
      (contextAtom_injective A p).extend_apply v _ a
    have hcomp : (fun a => vout (frameContextAtom A p a)) = v := funext hv
    refine ⟨W, vout, hW, hzW, ?_, ?_, ?_⟩
    · intro a ha
      rw [contextFormula_atoms] at ha
      obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
      rw [hv]
      cases a with
      | raw sign α => exact (hn _ hmem sign α rfl).elim
      | backgroundRaw l sign α => exact hrep (.backgroundRaw l sign α) hmem
      | background sign j l => exact hrep (.background sign j l) hmem
      | logarithm sign j l => exact hrep (.logarithm sign j l) hmem
      | cutoff c => exact hrep (.cutoff c) hmem
    · intro x hx
      apply (contextFormula_regularAt A p f vout x).mpr
      rw [hcomp]
      exact hreg x hx
    · intro word
      rw [contextFormula_eval, hcomp]
      exact hjet word

/-- The formula transport copies its jet function literally. -/
theorem frameContextFormulaEvaluation_jet {f : PacketFormula C}
    {fout : PacketFormula (framePolyCore A p)} (heq : frameContextFormula A p f = fout)
    (hn : ∀ a ∈ f.atoms, ∀ sign α, a ≠ .raw sign α) {D : Set ℂ}
    (V : FormulaEvaluation context f D) :
    (frameContextFormulaEvaluation A p R X O hsrc hXO hRO T context source bands heq hn V).jet = V.jet :=
  rfl

end Hilbert16.FramePolynomial
