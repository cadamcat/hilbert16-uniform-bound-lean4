import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.TerminalReads
/-! # Served points over the fringes

The bounds of the two adjacent sheets over a far point of a fringe pay the demands of their node. So the old trials which serve the
sheets give served points over the fringes of all bands, the last one included.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,494–537,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool} {sign : Bool}
  {j : Fin m}

theorem NodeReads.mono {g : GraphNode G sign j} {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {Y : Finset (Source m q × FlagExponent m)}
    {N : ℕ} {δ a c K K' : ℝ} (h : NodeReads symbols A₀ clean g J Y N δ a c K) (le : K ≤ K') : NodeReads symbols A₀ clean g J Y N δ a c K' :=
  ⟨h.solves, fun w hw => (h.inner w hw).trans le, fun w hw => (h.outer w hw).trans le,
    fun w hw => (h.rate w hw).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le),
    fun x hx at' hν t ht => (h.raws x hx at' hν t ht).mono le_rfl (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le), h.inner_regular, h.outer_regular, h.margin⟩

theorem NodeTransitions.mono {g : GraphNode G sign j} {Z : Finset (Source m q × FlagExponent m)} {β : ℝ} {N : ℕ} {K K' : ℝ}
    (h : NodeTransitions symbols A₀ clean g Z β N K) (le : K ≤ K') : NodeTransitions symbols A₀ clean g Z β N K' := fun x hx at' hν => by
  obtain ⟨T, between, smooth, bound⟩ := h x hx at' hν
  exact ⟨T, between, smooth, fun w hw => (bound w hw).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)⟩

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

variable (G symbols A₀ clean) in
/-- The demands of a node at some labels and budgets are paid far out by its bounds with one constant. The old transitions are read
at finitely many sets of labels, each with its own budget.
Source: `04-calculus.tex:46–77,95–127,280–306,889–996`. -/
def NodePaid (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (sign : Bool) (j : Fin m) (Y : Finset (Source m q × FlagExponent m))
    (Zs : List (Finset (Source m q × FlagExponent m) × ℝ)) (N : ℕ) (δ a c gain : ℝ) (D : Finset (Demand m n k q)) : Prop :=
  ∀ K : ℝ, ∃ far : ℝ, ∀ g : GraphNode G sign j, far ≤ (g.toNode symbols A₀).scale →
    NodeReads symbols A₀ clean g J Y N δ a c K → (∀ z ∈ Zs, NodeTransitions symbols A₀ clean g z.1 z.2 N K) →
    NodeTransitions symbols A₀ clean g (equationLabels m q) 1 N K → ∀ d ∈ D, (g.toNode symbols A₀).Meets clean gain c d

namespace SheetService

end SheetService

end Hilbert16.CleanRoom.Series
