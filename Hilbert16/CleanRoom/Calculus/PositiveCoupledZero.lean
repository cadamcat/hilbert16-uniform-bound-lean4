import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # The coupled pieces of the zero leaf

For the zero leaf the normalization of every coupled piece has zero exponents, so it is the constant one, and the piece
of band `j` is the raw of the zero prefix of that band. Its value at a point of its domain is the value of that raw.
Source: `03-separation.tex:270–294,1288–1299`; `04-calculus.tex:561–571`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A finite sum of formulas evaluates to the sum of the values. -/
theorem eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x = _
    rw [ih]
    rfl

/-- A normalization with zero exponents evaluates to one. -/
theorem eval_normalization_zero (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (j : Fin m)
    (x : ComplexSpace (n + k)) : (PacketFormula.normalization sign j (0 : Space m) : PacketFormula C).eval v x = 1 := by
  change Complex.exp ((PacketFormula.sum _).eval v x) = 1
  rw [eval_sum]
  have hzero : ((List.ofFn fun i : Fin m => (PacketFormula.mul (.constant (((0 : Space m) i : ℝ) : ℂ))
      (.exp (.atom (.logarithm sign j i))) : PacketFormula C)).map fun f => f.eval v x).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    change (((0 : Space m) i : ℝ) : ℂ) * _ = 0
    simp
  rw [hzero, Complex.exp_zero]

/-- The coupled formula of the zero leaf is the zero-prefix raw times a normalization evaluating to one. -/
theorem eval_coupledFormula_zero (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (j p : Fin m)
    (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p (0 : Space m) : PacketFormula C).eval v x =
      v (.raw sign ⟨j.castSucc, 0⟩) x := by
  have hexp : (fun i => if j ≤ i ∧ i < p then (0 : Space m) i else 0) = (0 : Space m) := by
    funext i
    simp
  have hprefix : prefixCoefficients (0 : Space m) j = 0 := by
    funext i
    rfl
  change v (.raw sign ⟨j.castSucc, prefixCoefficients (0 : Space m) j⟩) x *
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then (0 : Space m) i else 0) :
      PacketFormula C).eval v x = _
  rw [hexp, hprefix, eval_normalization_zero, mul_one]

/-- A formula evaluation of the coupled piece of the zero leaf has, at a point of its domain, the value of the
zero-prefix raw. Source: `03-separation.tex:270–294`. -/
theorem coupledFormula_zero_jet {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j p : Fin m} {D : Set ℂ} (V : FormulaEvaluation E (coupledFormula sign j p (0 : Space m)) D)
    {z : ℂ} (hz : z ∈ D) : V.jet [] z = (E.raw sign ⟨j.castSucc, 0⟩).jet [] z := by
  obtain ⟨W, v, _, hxW, hatoms, _, hjet⟩ := V.local_formula z hz
  have hmem : (PacketAtom.raw sign ⟨j.castSucc, 0⟩ : PacketAtom C) ∈
      (coupledFormula sign j p (0 : Space m) : PacketFormula C).atoms := by
    have hprefix : prefixCoefficients (0 : Space m) j = 0 := by
      funext i
      rfl
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients (0 : Space m) j⟩] ++ _
    rw [hprefix]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨r, htag, hW, heq⟩ := hatoms _ hmem
  have hdom : z ∈ E.domain sign ⟨j.castSucc, 0⟩ := V.atom_domains _ hmem hz
  rw [hjet []]
  change (coupledFormula sign j p (0 : Space m) : PacketFormula C).eval v (T.input z) = _
  rw [eval_coupledFormula_zero, heq hxW]
  exact (evaluation_jet_at_representative (E.raw sign ⟨j.castSucc, 0⟩) hdom ⟨r, hW hxW, htag⟩ []).symm

/-- A leaf with zero coordinates before `p` has zero prefix at every band `j ≤ p`. -/
theorem prefixCoefficients_lastZero {j p : Fin m} (hj : j ≤ p) {ell : Space m}
    (hell : ∀ i : Fin m, i < p → ell i = 0) : prefixCoefficients ell j = 0 := by
  funext i
  exact hell _ (lt_of_lt_of_le (Fin.lt_def.mpr i.isLt) hj)

/-- The coupled formula of a band `j ≤ p` at a leaf with zero coordinates before `p` is the zero-prefix raw times a
normalization evaluating to one. -/
theorem eval_coupledFormula_lastZero (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) {j p : Fin m}
    (hj : j ≤ p) {ell : Space m} (hell : ∀ i : Fin m, i < p → ell i = 0) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell : PacketFormula C).eval v x = v (.raw sign ⟨j.castSucc, 0⟩) x := by
  have hexp : (fun i => if j ≤ i ∧ i < p then ell i else 0) = (0 : Space m) := by
    funext i
    split_ifs with h
    · exact hell i h.2
    · rfl
  have hprefix : prefixCoefficients ell j = 0 := prefixCoefficients_lastZero hj hell
  change v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x *
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0) :
      PacketFormula C).eval v x = _
  rw [hexp, hprefix, eval_normalization_zero, mul_one]

/-- A formula evaluation of the coupled piece of a band `j ≤ p` at a leaf with zero coordinates before `p` has, at a
point of its domain, the value of the zero-prefix raw. -/
theorem coupledFormula_lastZero_jet {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j p : Fin m} (hj : j ≤ p) {ell : Space m} (hell : ∀ i : Fin m, i < p → ell i = 0) {D : Set ℂ}
    (V : FormulaEvaluation E (coupledFormula sign j p ell) D) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, 0⟩).jet [] z := by
  obtain ⟨W, v, _, hxW, hatoms, _, hjet⟩ := V.local_formula z hz
  have hprefix : prefixCoefficients ell j = 0 := prefixCoefficients_lastZero hj hell
  have hmem : (PacketAtom.raw sign ⟨j.castSucc, 0⟩ : PacketAtom C) ∈
      (coupledFormula sign j p ell : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩] ++ _
    rw [hprefix]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨r, htag, hW, heq⟩ := hatoms _ hmem
  have hdom : z ∈ E.domain sign ⟨j.castSucc, 0⟩ := V.atom_domains _ hmem hz
  rw [hjet []]
  change (coupledFormula sign j p ell : PacketFormula C).eval v (T.input z) = _
  rw [eval_coupledFormula_lastZero v sign hj hell, heq hxW]
  exact (evaluation_jet_at_representative (E.raw sign ⟨j.castSucc, 0⟩) hdom ⟨r, hW hxW, htag⟩ []).symm

/-- In the collar of a band before the outer one, the glued coupled value lies within the difference of the two adjacent
pieces from the next piece. Source: `03-separation.tex:270–294`. -/
theorem coupled_value_sub_next_le {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m} (P : CoupledPacket E sign p ell H)
    (j : Fin m) (hj : j < p) {z : ℂ} (collar : z ∈ (T.geometry.room sign j).collar)
    (domain : z ∈ coupledDomain T.geometry sign p) (window : T.InWindow H z.re) :
    ‖P.value z - (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
      ‖(P.piece j hj.le).jet [] z - (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ := by
  obtain ⟨χ, hχ, hval⟩ := (P.joinRule j hj).real_range z collar
  rw [P.interpolation j hj z collar domain window, ← hval]
  set a := (P.piece j hj.le).jet [] z
  set c := (P.piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
    (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z
  have heq : (1 - (χ : ℂ)) * a + (χ : ℂ) * c - c = ((1 - χ : ℝ) : ℂ) * (a - c) := by
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hχ.2])]
  have hn := norm_nonneg (a - c)
  nlinarith [hχ.1]

end Hilbert16.CleanRoom
