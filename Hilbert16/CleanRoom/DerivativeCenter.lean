import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The derivative coordinate and its center polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace PacketFormula

variable (f : PacketFormula d n m k) (z : Fin n) (p l : ℕ)

/-- Form all lower derivatives on the ambient chart. The
restriction to the derivative center is performed afterwards.
Source: `05-elimination.tex:710–743`. -/
def centerSum : ℕ → PacketFormula d n m k
  | 0 => .const 0
  | i + 1 => .add (centerSum i) (((deriv z)^[i] f).pow (2 * (l / (p - i))))

variable (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (x : Space (n + k))

theorem eval_power (a : ℕ) :
    (f.pow a).eval base scale x = (f.eval base scale x) ^ a := by
  induction a with
  | zero => simp [pow, eval]
  | succ a ih => simp only [pow, eval, ih, pow_succ]

theorem eval_centerSum (q : ℕ) :
    (f.centerSum z p l q).eval base scale x =
      ∑ i ∈ Finset.range q, (((deriv z)^[i] f).eval base scale x) ^ (2 * (l / (p - i))) := by
  induction q with
  | zero => simp [centerSum, eval]
  | succ i ih => simp only [centerSum, eval, ih, eval_power, Finset.sum_range_succ]

theorem term_le_center (i : ℕ) (hi : i < p - 1) :
    |((deriv z)^[i] f).eval base scale x| ^ (2 * (l / (p - i))) ≤
      (f.centerSum z p l (p - 1)).eval base scale x := by
  rw [eval_centerSum, pow_mul, sq_abs, ← pow_mul]
  apply Finset.single_le_sum _ (Finset.mem_range.mpr hi)
  intro j _
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem degree_identity (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (i : ℕ) (hi : i < p - 1) : 2 * (l / (p - i)) * (p - i) = 2 * l := by
  rw [mul_assoc, Nat.div_mul_cancel (multiple _ (by omega) (by omega))]

end PacketFormula

namespace Endpoint

/-- The selected normalized field is the last stored slot after
an ordinary affine change to the chosen direction. The division
reads precisely the position of the distinguished parent scalar.
Source: `05-elimination.tex:691–705,710–748,870–898`. -/
def NormalizedDirection (Y : Endpoint source) (parent : ℕ) (z : Fin Y.n) (p : ℕ) : Prop :=
  (Reached source fun X =>
    X.Earlier Y ∧ Y.d = X.d + 1 ∧
    ∃ (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)
      (c : Space X.n) (L : Space X.n ≃L[ℝ] Space X.n),
      i.val = parent ∧
      Y.instructions = X.instructions ++ [.absorb (X.division i h), .affine X.b c L]) ∧
  ∃ (f : Space Y.n → ℝ) (hf : AnalyticAt ℝ f Y.b),
    (∀ sign, ((Y.slots (Fin.last Y.d)).core.tree.array sign).coeff 0 =
      realCoefficientGerm f hf) ∧
    (∀ i < p, iteratedFDeriv ℝ i f Y.b (fun _ => Pi.single z 1) = 0) ∧
    iteratedFDeriv ℝ p f Y.b (fun _ => Pi.single z 1) ≠ 0

/-- First store the even sum of all the lower derivatives, then
replace the last coordinate by the next derivative and set it to
zero. This identifies the particular slot read by the center call.
Source: `05-elimination.tex:710–748`. -/
def DerivativeCenter (U J : Endpoint source) (parent : ℕ) (i : Fin (J.d + 1)) (l : ℕ) : Prop :=
  Reached source fun Y => Reached source fun W =>
    ∃ (p a : ℕ) (z : Fin Y.n) (b : Space a) (axis : Space 1),
      1 < p ∧ 0 < l ∧ (∀ j, 1 ≤ j → j ≤ p → j ∣ l) ∧
      Y.n = a + 1 ∧ z.val = a ∧ Y.NormalizedDirection parent z p ∧
      Y.Earlier W ∧ W.Earlier J ∧ W.Earlier U ∧
      J.n = a ∧ i.val = Y.d + 1 ∧
      W.instructions = Y.instructions ++
        [.absorb ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d + 1) Y.n Y.m Y.k).centerSum z p l (p - 1))] ++
        Replacement.regular b axis 0
          ((PacketFormula.deriv (Fin.last a))^[p - 1]
            (PacketFormula.base (Fin.last Y.d).castSucc :
              PacketFormula (Y.d + 2) (a + 1) Y.m Y.k)) ∧
      J.instructions = W.instructions ++ [.restrict a] ∧
      ∃ tail : List Instruction, U.instructions = W.instructions ++ tail ∧
        ∀ instr ∈ tail, match instr with
          | .absorb _ | .select | .narrow .. => True
          | _ => False

end Endpoint

/-- The visible monomial belongs to the actual derivative-center
sum on the same augmented flag. Its old physical inputs are read
through the exact center chart before the scaling is performed.
Source: `05-elimination.tex:733–766`. -/
def CenterScale (U : Endpoint source) (γ : Space U.m) (l : ℕ) : Prop :=
  Reached source fun Y => Reached source fun J => Reached source fun Z =>
    ∃ (i : Fin (Y.d + 1)) (C : Segment Y J Z) (hits : C.Hits),
      (∃ parent, U.DerivativeCenter J parent (C.retention.slot i) l) ∧ C.noRestriction ∧
      (∃ (r : ℕ) (L : Layout C 0 r), ∀ᶠ a in atTop,
        (fderiv ℝ (L.square a) (L.anchor a)).IsInvertible) ∧
      let hslot := C.outputSlot i hits.slots
      ∃ h : ¬ (Z.slots hslot).core.tree.array.IsZero,
        let ν := Z.firstExponent hslot h
        (∀ sign, Germ.value (((Z.slots hslot).core.tree.array sign).coeff ν : Germ (𝓝 Z.b) ℂ) ≠ 0) ∧
        HEq (exponentCoordinates Z.m ν) ((2 * l) • γ)

#print axioms PacketFormula.term_le_center
#print axioms PacketFormula.degree_identity
#print axioms CenterScale

end Hilbert16.CleanRoom
