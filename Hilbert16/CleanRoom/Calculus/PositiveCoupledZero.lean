import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # The coupled pieces of the zero leaf

For the zero leaf the normalization of every coupled piece has zero exponents, so it is the constant one, and the piece
of band `j` is the raw of the zero prefix of that band. Its value at a point of its domain is the value of that raw.
Source: `03-separation.tex:270–294,1288–1299`; `04-calculus.tex:561–571`. -/

set_option autoImplicit false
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

#print axioms prefixCoefficients_lastZero
#print axioms eval_coupledFormula_lastZero
#print axioms coupledFormula_lastZero_jet
#print axioms eval_sum
#print axioms eval_normalization_zero
#print axioms eval_coupledFormula_zero
#print axioms coupledFormula_zero_jet

/-- The terminal value of the zero leaf with zero last exponent is, inside the interior of a band of the selected test
and in the window of its bounds, the zero-prefix raw of that band on the selected evaluation.
Source: `03-separation.tex:270–294,1128–1147,1288–1299`. -/
theorem terminalIsolation_value_zero {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    {G : SelectedCoupledPrefix V p (0 : Space m)} {earlier : EarlierTerminalZero G 0}
    (I : TerminalIsolation G 0 last earlier) (sign : Bool) (j : Fin m) (hj : j ≤ p) {z : ℂ}
    (interior : z ∈ coupledInterior I.next.test.geometry sign j p)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    I.value sign z = ((I.next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] z := by
  rw [I.value_formula, I.normalizer_formula]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [(I.next.coupled.packet () sign).interior_identity j hj z interior domain window]
  exact coupledFormula_zero_jet ((I.next.coupled.packet () sign).piece j hj) ⟨interior.1, by
    have hprefix : prefixCoefficients (0 : Space m) j = 0 := by
      funext i
      rfl
    rw [hprefix]
    exact raw⟩

#print axioms terminalIsolation_value_zero

open Filter Topology in
/-- Along points of the inner terminal domains at the anchors, inside the interior of a band of the selected tests,
the zero-prefix raws of that band on the selected evaluations converge to the terminal coefficient, for the zero leaf
with zero last exponent. Source: `03-separation.tex:1288–1299,1409–1427`; `04-calculus.tex:561–571`. -/
theorem tendsto_raw_of_terminal {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p (0 : Space m) 0 last) {t : Space n} (limits : TerminalWindowLimits T t)
    (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q)
    (anchor : ∀ q, (z q).re = T.anchor q) (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (interior : ∀ q, z q ∈ coupledInterior (T.isolated q).next.test.geometry sign j p)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    Tendsto (fun q => (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)) atTop
      (𝓝 (T.coefficient true t)) := by
  have h := limits.inner_limit z domain anchor
  refine h.congr fun q => ?_
  rw [selects q]
  exact terminalIsolation_value_zero (T.isolated q) sign j hj (interior q) (coupled q) (window q) (raw q)

#print axioms tendsto_raw_of_terminal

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

#print axioms coupled_value_sub_next_le

end Hilbert16.CleanRoom
