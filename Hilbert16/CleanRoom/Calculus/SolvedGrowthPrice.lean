import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedGrowthDemands
import Hilbert16.CleanRoom.Calculus.SolvedGrowthOrders
/-! # The request-level growth price of a solved member

For each growth shape, sum the absolute values of the old prices of
the scalar, the equations and the finitely many owning tails. The
number of sources and backgrounds pays the common atlas price. The
working controls can change the replies and their thresholds but do
not change this price of a requested shape.
Source: `03-separation.tex:91–112`; `04-calculus.tex:95–109,288–304,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} {X : SolvedMembers G old C'} {e : Fin v}

namespace MemberSetting

variable (M : MemberSetting X e) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q)
  (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m)
  (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)
  (g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ)
  (tails : ∀ (T : Finset (OldItem m q)) (bands : List (Bool × Fin m)) (d : ℕ) (j : Fin m) (i : Fin q) (im : Bool),
    {Q : PacketRequest m (n + q) k (Fin.append b u) // TailRequest j Q})

/-- The old prices of a single growth request. -/
def growthSourcePrice (Q : PacketRequest m n k b) :
    Unit ⊕ (Fin q ⊕ (Fin (partsOf (M.oldItems J) Q).length × Fin m × Fin q × Bool)) → ℝ :=
  let d := M.growthOrder Q
  let need := (M.memberKept J equation ctx symbolSet free band).request Q d (concentricRoom (Fin.append b u) one_pos)
  fun
  | .inl _ => g e (need e)
  | .inr (.inl r) => g (equation r) (need (equation r))
  | .inr (.inr (p, j, i, im)) =>
    let part := (partsOf (M.oldItems J) Q).get p
    let want := tails part.1 part.2 d j i im
    let symbol := contextSymbols S j (unknownDerivativeSlot n k i im)
    symbol.growth want.1 (g ctx (symbol.demand want.1 want.2))

/-- One nonnegative bound of the old source prices, before assembling
the simultaneous atlas estimates. -/
def growthSourceTotal (Q : PacketRequest m n k b) : ℝ :=
  ∑ p, |M.growthSourcePrice J equation ctx symbolSet free band g tails Q p|

theorem growthSourcePrice_le (Q : PacketRequest m n k b)
    (p : Unit ⊕ (Fin q ⊕ (Fin (partsOf (M.oldItems J) Q).length × Fin m × Fin q × Bool))) :
    |M.growthSourcePrice J equation ctx symbolSet free band g tails Q p| ≤ M.growthSourceTotal J equation ctx symbolSet free band g tails Q :=
  Finset.single_le_sum (fun p _ => abs_nonneg (M.growthSourcePrice J equation ctx symbolSet free band g tails Q p))
    (Finset.mem_univ p)

/-- The solved growth price uses a representative of the finite
occurrences and words of the request. -/
def growthPrice (Q : PacketRequest m n k b) : ℝ :=
  let Q₀ := (growthItems Q).shapeRep
  let κ := (Nat.card (Option (Fin m)) : ℝ) * ((Nat.card (Source m q) : ℝ) * M.growthSourceTotal J equation ctx symbolSet free band g tails Q₀)
  growthConstant (M.growthOrder Q₀) (max 1 (2 * κ))

theorem growthPrice_sameShape {Q Q' : PacketRequest m n k b} (same : Q.SameGrowthShape Q') :
    M.growthPrice J equation ctx symbolSet free band g tails Q = M.growthPrice J equation ctx symbolSet free band g tails Q' := by
  unfold growthPrice
  rw [PacketRequest.shapeRep_eq (growthItems_sameShape same)]

end MemberSetting

end Hilbert16.CleanRoom.Series
