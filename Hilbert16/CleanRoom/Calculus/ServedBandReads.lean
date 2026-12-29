import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.OtherSign
import Hilbert16.CleanRoom.Calculus.RealRayReads
/-! # The sheets over all bands are read

At and above the real ray the sheets are read along the served trials. Below it the first bands of the two signs have one
determination, with the same logarithms, so the sheet of the other sign is read there. Together the sheets over all far points at or
below the sides are read.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–205,276–277`; `04-calculus.tex:46–77,90–127,233–241,675–687,905–977`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section First

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b} {W : PacketRequest m n k b}
  {T : PacketTest F n b W}

/-- The first bands of the two signs have one determination. -/
theorem first_lift (seed : PacketFlagEvaluation K T) (sign sign' : Bool) {j : Fin m} (first : j.val = 0) : seed.lift sign j = seed.lift sign' j := by
  obtain rfl : j = K.firstBand := Fin.ext (first.trans K.firstBand_zero.symm)
  cases sign <;> cases sign'
  · rfl
  · exact seed.root_lifts.symm
  · exact seed.root_lifts
  · rfl

/-- At a point of the first rooms of both signs the backgrounds have the same values. Source: `04-calculus.tex:141–173,233–241`. -/
theorem first_backgrounds (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) (l : Fin m) :
    (T.geometry.determination sign j).background z l = (T.geometry.determination sign' j).background z l := by
  obtain ⟨r⟩ := exists_representative (seed.background sign j l) hz
  obtain ⟨r'⟩ := exists_representative (seed.background sign' j l) hz'
  have value := (evaluation_jet (seed.background sign j l) hz r []).symm.trans (seed.background_identity sign j l z hz)
  have value' := (evaluation_jet (seed.background sign' j l) hz' r' []).symm.trans (seed.background_identity sign' j l z hz')
  rw [← value, ← value']
  have lift := seed.background_lift sign j l
  have lift' := (seed.background_lift sign' j l).trans (first_lift seed sign' sign first)
  clear value value'
  revert r r'
  rw [lift, lift', K.background_raw_identity, K.background_raw_identity]
  intro r r'
  exact (root_signs_at (K.backgroundAtlas l) (α := ⟨j.castSucc, 0⟩) (Fin.ext first) r r').eq_of_nhds

/-- At a point of the first rooms of both signs all logarithms agree. Source: `02-flags.tex:352–364`; `04-calculus.tex:141–173,233–241`. -/
theorem first_logarithms (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T.geometry.determination sign' j).logarithm l z := by
  induction l using WellFoundedGT.induction with
  | ind l ih =>
    have dom := T.geometry.domain_inside sign j hz
    have dom' := T.geometry.domain_inside sign' j hz'
    by_cases free : l ∈ range F.freeNode
    · obtain ⟨a, rfl⟩ := free
      rw [(T.geometry.determination sign j).free_identity z dom, (T.geometry.determination sign' j).free_identity z dom']
    · rw [(T.geometry.determination sign j).dependency_identity z dom l free, (T.geometry.determination sign' j).dependency_identity z dom' l free,
        first_backgrounds seed first hz hz' l]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
      by_cases later : l < i
      · rw [ih i later]
      · rw [F.triangular l i (not_lt.mp later)]
        simp

/-- The first bands of the two signs have one size. -/
theorem first_ownSize (seed : PacketFlagEvaluation K T) {sign sign' : Bool} {j : Fin m} (first : j.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T.geometry.room sign' j).domain) : ownSize T sign j z = ownSize T sign' j z := by
  classical
  have none : T.path.enteringExceptional j = 0 := by simp [FreePath.enteringExceptional, first]
  have scale : (T.geometry.determination sign j).scale j z = (T.geometry.determination sign' j).scale j z :=
    congrArg Complex.exp (first_logarithms seed first hz hz' j)
  simp only [ownSize, none, ite_self, scale]

end First

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
  {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

end Hilbert16.CleanRoom.Series
