import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.RootTargets.RootGeometry
/-
The first-band coupled formula is the raw root packet.

No exponent is selected before the first band, so the normalization factor
is identically one and the formula evaluates as the raw root atom.
Source: 03-separation.tex:114–120,270–294.
-/
namespace Hilbert16.RootTargets

open Hilbert16.Blueprint
open Hilbert16.PacketCalculus

/-- The empty prefix at a first-band index is the root label. -/
theorem zero_band_raw_label {m : ℕ} {j : Fin m} (hj : j.val = 0) (ell : Space m) :
    (⟨j.castSucc, prefixCoefficients ell j⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨v, hv⟩
  dsimp only [Fin.val_mk] at hj
  subst v
  unfold PacketLabel.root
  apply Sigma.ext (by rfl)
  apply heq_of_eq
  funext i
  exact Fin.elim0 i

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- At the first band the coupled formula is the raw root value. -/
theorem root_coupledFormula_eval (sign : Bool) {j p : Fin m} (hp : p.val = 0)
    (ell : Space m) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell).eval v x =
      v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x := by
  have hnorm : (PacketFormula.normalization sign j
      (fun i => if j ≤ i ∧ i < p then ell i else 0)).eval v x = 1 := by
    rw [normalization_eval]
    have hsum : ∑ i : Fin m,
        Complex.ofReal (if j ≤ i ∧ i < p then ell i else (0 : ℝ)) *
          Complex.exp (v (.logarithm sign j i) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [root_normalization_exponent hp ell i, Complex.ofReal_zero, zero_mul]
    rw [hsum, Complex.exp_zero]
  unfold coupledFormula
  simp only [PacketFormula.eval]
  rw [hnorm, mul_one]

#print axioms zero_band_raw_label
#print axioms root_coupledFormula_eval

end Hilbert16.RootTargets
