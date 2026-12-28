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
import Hilbert16.CleanRoom.Calculus.PositiveCoupledZero
import Hilbert16.CleanRoom.Calculus.PositiveInsidePoint
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Separation.TerminalComparisonPackage
/-! # The terminal value at a leaf with one positive exponent

At a leaf whose only nonzero exponent is `a` at one band `r`, the coupled piece of a band `j ≤ r` is the zero-prefix
raw of band `j` times `exp (a Z_r)`, with `Z_r` the scale of band `r` in the determination of band `j`. When the
exponent sits at the last band it is the terminal normalizer, and the free identity of the determination makes it the
same scale. So the bounded terminal values of such a leaf (the Cauchy windows), or its terminal limit, bound the
zero-prefix raw by a constant times `exp (-a Re Z_r)` at points clear of the previous collar: a positive dummy exponent
in the zero-subtree estimate.
Source: `03-separation.tex:270–294,1409–1427`; `04-calculus.tex:588–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- An atom of a member of a list of formulas is an atom of their sum. -/
theorem mem_atoms_sum {a : PacketAtom C} {f : PacketFormula C} {fs : List (PacketFormula C)} (hf : f ∈ fs)
    (ha : a ∈ f.atoms) : a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    change a ∈ g.atoms ++ (PacketFormula.sum gs).atoms
    rcases List.mem_cons.mp hf with rfl | hgs
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (ih hgs)

/-- The prefix of a band at or before `r` of the exponent with one entry at `r` is zero. -/
theorem prefixCoefficients_single {j r : Fin m} (hjr : j ≤ r) (a : ℝ) :
    prefixCoefficients (Pi.single r a : Space m) j = 0 := by
  funext i
  have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ r := by
    intro h
    have h1 : i.val = r.val := congrArg Fin.val h
    have h2 : i.val < j.val := i.isLt
    have h3 : j.val ≤ r.val := hjr
    omega
  show (Pi.single r a : Space m) ⟨i.val, lt_trans i.isLt j.isLt⟩ = 0
  simp [hne]

/-- A normalization with one nonzero exponent `a` at band `r` evaluates to `exp (a exp L_r)`. -/
theorem eval_normalization_single (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (j r : Fin m) (a : ℝ)
    (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j (Pi.single r a : Space m) : PacketFormula C).eval v x =
      Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign j r) x)) := by
  change Complex.exp ((PacketFormula.sum _).eval v x) = _
  rw [eval_sum]
  congr 1
  rw [List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single r]
  · change (((Pi.single r a : Space m) r : ℝ) : ℂ) * Complex.exp (v (.logarithm sign j r) x) = _
    rw [Pi.single_eq_same]
  · intro i _ hi
    change (((Pi.single r a : Space m) i : ℝ) : ℂ) * Complex.exp (v (.logarithm sign j i) x) = 0
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- The coupled formula of band `j` at a leaf with one exponent `a` at a band `r` with `j ≤ r < p` is the zero-prefix
raw of band `j` times `exp (a exp L_r)`. -/
theorem eval_coupledFormula_single (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) {j p r : Fin m}
    (hjr : j ≤ r) (hrp : r < p) (a : ℝ) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p (Pi.single r a : Space m) : PacketFormula C).eval v x =
      v (.raw sign ⟨j.castSucc, 0⟩) x * Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign j r) x)) := by
  have hexp : (fun i => if j ≤ i ∧ i < p then (Pi.single r a : Space m) i else 0) = (Pi.single r a : Space m) := by
    funext i
    by_cases hi : i = r
    · subst hi
      simp [hjr, hrp]
    · simp [hi]
  change v (.raw sign ⟨j.castSucc, prefixCoefficients (Pi.single r a : Space m) j⟩) x *
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then (Pi.single r a : Space m) i else 0) :
      PacketFormula C).eval v x = _
  rw [hexp, prefixCoefficients_single hjr, eval_normalization_single]

/-- A formula evaluation of the coupled piece of band `j` at a leaf with one exponent `a` at a band `r` with
`j ≤ r < p` has, at a point of its domain, the zero-prefix raw of band `j` times `exp (a Z_r)`.
Source: `03-separation.tex:270–294`. -/
theorem coupledFormula_single_jet {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j p r : Fin m} (hjr : j ≤ r) (hrp : r < p) {a : ℝ} {D : Set ℂ}
    (V : FormulaEvaluation E (coupledFormula sign j p (Pi.single r a : Space m)) D) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, 0⟩).jet [] z *
      Complex.exp ((a : ℂ) * (T.geometry.determination sign j).scale r z) := by
  obtain ⟨W, v, _, hxW, hatoms, _, hjet⟩ := V.local_formula z hz
  have hraw : (PacketAtom.raw sign ⟨j.castSucc, 0⟩ : PacketAtom C) ∈
      (coupledFormula sign j p (Pi.single r a : Space m) : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients (Pi.single r a : Space m) j⟩] ++ _
    rw [prefixCoefficients_single hjr]
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hlog : (PacketAtom.logarithm sign j r : PacketAtom C) ∈
      (coupledFormula sign j p (Pi.single r a : Space m) : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients (Pi.single r a : Space m) j⟩] ++
      (PacketFormula.sum (List.ofFn (fun i : Fin m => (PacketFormula.mul
        (.constant ((((fun i => if j ≤ i ∧ i < p then (Pi.single r a : Space m) i else 0) i : ℝ)) : ℂ))
        (.exp (.atom (.logarithm sign j i))) : PacketFormula C)))).atoms
    refine List.mem_append_right _ (mem_atoms_sum (List.mem_ofFn.mpr ⟨r, rfl⟩) ?_)
    change _ ∈ ([] : List (PacketAtom C)) ++ [PacketAtom.logarithm sign j r]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨rr, htag, hW, heq⟩ := hatoms _ hraw
  obtain ⟨rl, htagl, hWl, heql⟩ := hatoms _ hlog
  have hdom : z ∈ E.domain sign ⟨j.castSucc, 0⟩ := V.atom_domains _ hraw hz
  have hroom : z ∈ (T.geometry.room sign j).domain := V.atom_domains _ hlog hz
  have hrv : v (.raw sign ⟨j.castSucc, 0⟩) (T.input z) = (E.raw sign ⟨j.castSucc, 0⟩).jet [] z :=
    (heq hxW).trans
      (evaluation_jet_at_representative (E.raw sign ⟨j.castSucc, 0⟩) hdom ⟨rr, hW hxW, htag⟩ []).symm
  have hlv : v (.logarithm sign j r) (T.input z) = (T.geometry.determination sign j).logarithm r z :=
    ((heql hxW).trans
      (evaluation_jet_at_representative (E.logarithm sign j r) hroom ⟨rl, hWl hxW, htagl⟩ []).symm).trans
      (E.logarithm_identity sign j r z hroom)
  rw [hjet []]
  change (coupledFormula sign j p (Pi.single r a : Space m) : PacketFormula C).eval v (T.input z) = _
  rw [eval_coupledFormula_single v sign hjr hrp a, hrv, hlv]
  rfl

/-- A point of the room of band `j`, at or below the inner edge of its own collar and outside the collar of band
`j - 1`, lies in the closed interior of band `j`. -/
theorem mem_coupledClosedInterior_of_clear {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j p : Fin m)
    {z : ℂ} (room : z ∈ (G.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (G.room sign j).good z.re - (G.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (G.room sign ⟨j.val - 1, by omega⟩).collar) :
    z ∈ coupledClosedInterior G sign j p := by
  refine ⟨room, fun h => ?_, below⟩
  have hstart : G.commonStart < z.re := G.commonStart_lt_of_mem_room room
  by_contra hc
  replace hc := not_le.mp hc
  have entering := G.entering_boundary sign j h z.re hstart
  have hlow : (G.room sign j).lower z.re < signedHeight sign z := room.2.1
  have hpast : (G.room sign ⟨j.val - 1, by omega⟩).start < z.re := by
    rw [G.common_start sign _]
    exact hstart
  obtain ⟨h1, h2, h3⟩ := (G.room sign ⟨j.val - 1, by omega⟩).ordered z.re hpast
  have hsw := (G.room sign ⟨j.val - 1, by omega⟩).side_positive z.re hpast
  exact clear h ⟨⟨hpast, by linarith, by linarith⟩, by rw [abs_lt]; constructor <;> linarith⟩

/-- The terminal value of a leaf with one exponent `a` at a band `r` before the last band, at a point of the room of a
band `j ≤ r` at or below the inner edge of its collar and clear of the collar of band `j - 1`, is the zero-prefix raw
of band `j` times `exp (a Z_r)`. Source: `03-separation.tex:270–294,1128–1147`. -/
theorem terminalIsolation_value_single {D : PacketData C} {V : PacketPathSupply C D} {p r : Fin m}
    {last : p.val + 1 = m} {a : ℝ} {G : SelectedCoupledPrefix V p (Pi.single r a : Space m)}
    {earlier : EarlierTerminalZero G 0} (I : TerminalIsolation G 0 last earlier) (sign : Bool) {j : Fin m}
    (hjr : j ≤ r) (hrp : r < p) {z : ℂ}
    (room : z ∈ (I.next.test.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    I.value sign z = ((I.next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] z *
      Complex.exp ((a : ℂ) * (I.next.test.geometry.determination sign j).scale r z) := by
  have hj : j ≤ p := le_trans hjr hrp.le
  rw [I.value_formula, I.normalizer_formula]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [coupled_value_eq_piece_of_closedInterior (I.next.coupled.packet () sign) j hj
    (mem_coupledClosedInterior_of_clear _ sign j p room below clear) domain window]
  exact coupledFormula_single_jet hjr hrp ((I.next.coupled.packet () sign).piece j hj)
    ⟨room, by rw [prefixCoefficients_single hjr]; exact raw⟩

/-- The terminal value of the leaf with zero prefix and last exponent `a`, at a point of the room of a band `j` at or
below the inner edge of its collar and clear of the collar of band `j - 1`, is the zero-prefix raw of band `j` times
`exp (a Z_p)`, by the free identity of the determination of band `j` at the last free index.
Source: `03-separation.tex:270–294,1128–1147`. -/
theorem terminalIsolation_value_last {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {a : ℝ} {ell : Space m} (hell : ∀ i : Fin m, i < p → ell i = 0)
    {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier) (sign : Bool) {j : Fin m}
    (hj : j ≤ p) {z : ℂ}
    (room : z ∈ (I.next.test.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    I.value sign z = ((I.next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] z *
      Complex.exp ((a : ℂ) * (I.next.test.geometry.determination sign j).scale p z) := by
  have hprefix : prefixCoefficients ell j = 0 := prefixCoefficients_lastZero hj hell
  have hfree : (I.next.test.geometry.determination sign j).scale p z =
      Complex.exp (I.next.test.path.freeLog z I.lastFree) := by
    have h := (I.next.test.geometry.determination sign j).free_identity z
      (I.next.test.geometry.domain_inside sign j room) I.lastFree
    rw [I.last_free] at h
    unfold BandDetermination.scale
    rw [h]
  rw [I.value_formula, I.normalizer_formula,
    coupled_value_eq_piece_of_closedInterior (I.next.coupled.packet () sign) j hj
      (mem_coupledClosedInterior_of_clear _ sign j p room below clear) domain window,
    coupledFormula_lastZero_jet hj hell ((I.next.coupled.packet () sign).piece j hj) ⟨room, by rw [hprefix]; exact raw⟩,
    hfree]

/-- A convergent value equal to `w exp (a Z)` eventually bounds `w` by `(|L| + 1) exp (-a Re Z)`, with `L` the
limit. -/
theorem eventually_norm_le_exp_of_tendsto {x w Z : ℕ → ℂ} {a : ℝ} {L : ℂ} (lim : Tendsto x atTop (𝓝 L))
    (eq : ∀ᶠ q in atTop, x q = w q * Complex.exp ((a : ℂ) * Z q)) :
    ∀ᶠ q in atTop, ‖w q‖ ≤ (‖L‖ + 1) * Real.exp (-a * (Z q).re) := by
  have small : ∀ᶠ q in atTop, ‖x q‖ < ‖L‖ + 1 := lim.norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [small, eq] with q hq heq
  rw [heq, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul] at hq
  calc ‖w q‖ = ‖w q‖ * Real.exp (a * (Z q).re) * Real.exp (-a * (Z q).re) := by
        rw [mul_assoc, ← Real.exp_add, show a * (Z q).re + -a * (Z q).re = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (‖L‖ + 1) * Real.exp (-a * (Z q).re) := mul_le_mul_of_nonneg_right hq.le (Real.exp_pos _).le

/-- Along anchored points of the inner terminal domains of a terminal family at a leaf with one exponent `a` at a band
`r` before the last band with real limit `t`, placed in the room of a band `j ≤ r` at or below the inner
edge of its collar and clear of the collar of band `j - 1`, the zero-prefix raws of band `j` are eventually at most
`(|c| + 1) exp (-a Re Z_r)`, with `c` the terminal coefficient at `t`. Source: `03-separation.tex:1409–1427`; `04-calculus.tex:588–605`. -/
theorem eventually_raw_le_of_single {D : PacketData C} {V : PacketPathSupply C D} {p r : Fin m}
    {last : p.val + 1 = m} {a : ℝ} (T : ControlledTerminalFamily V p (Pi.single r a : Space m) 0 last) {t : Space n}
    (limits : TerminalWindowLimits T t) (sign : Bool) {j : Fin m} (hjr : j ≤ r)
    (hrp : r < p) (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q) (anchor : ∀ q, (z q).re = T.anchor q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    ∀ᶠ q in atTop, ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤
      (‖T.coefficient true t‖ + 1) * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale r (z q)).re) := by
  have lim := limits.inner_limit z domain anchor
  exact eventually_norm_le_exp_of_tendsto lim (Eventually.of_forall fun q => by
    rw [selects q]
    exact terminalIsolation_value_single (T.isolated q) sign hjr hrp (room q) (below q) (clear q) (coupled q)
      (window q) (raw q))

/-- The same at the leaf with zero prefix and last exponent `a`: the zero-prefix raws of a band `j ≤ p` are eventually
at most `(|c| + 1) exp (-a Re Z_p)`. Source: `03-separation.tex:1409–1427`; `04-calculus.tex:588–605`. -/
theorem eventually_raw_le_of_last {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {a : ℝ} (T : ControlledTerminalFamily V p (0 : Space m) a last) {t : Space n}
    (limits : TerminalWindowLimits T t) (sign : Bool) {j : Fin m} (hj : j ≤ p)
    (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q) (anchor : ∀ q, (z q).re = T.anchor q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    ∀ᶠ q in atTop, ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤
      (‖T.coefficient true t‖ + 1) * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale p (z q)).re) := by
  have lim := limits.inner_limit z domain anchor
  exact eventually_norm_le_exp_of_tendsto lim (Eventually.of_forall fun q => by
    rw [selects q]
    exact terminalIsolation_value_last (fun _ _ => rfl) (T.isolated q) sign hj (room q) (below q) (clear q) (coupled q)
      (window q)
      (raw q))

/-- The values of a terminal family on its inner domains are eventually bounded: by the Cauchy windows the corrected
values are bounded and differ from the values by at most a constant times `exp (-left)`, and the left edges follow
the anchors to infinity. Source: `03-separation.tex:1128–1209`. -/
theorem exists_terminal_value_bound {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {e : ℝ} {last : p.val + 1 = m} (T : ControlledTerminalFamily V p ell e last) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ∀ z ∈ T.domain q, ‖T.value q z‖ ≤ M := by
  obtain ⟨B⟩ := Packages.separation_terminal_cauchy_windows_proof T
  refine ⟨B.correctedBound + B.correctionConstant, ?_⟩
  have hleft : ∀ᶠ q in atTop, 0 ≤ T.left q := by
    filter_upwards [T.anchors_far.eventually (eventually_ge_atTop T.backstep)] with q hq
    linarith [T.left_backstep q]
  filter_upwards [hleft] with q hq z hz
  have h1 := B.corrected_bound q z (subset_closure hz)
  have h2 := B.correction_bound q z
  have h3 : Real.exp (-T.left q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc ‖T.value q z‖ = ‖T.corrected q z - (T.corrected q z - T.value q z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖T.corrected q z‖ + ‖T.corrected q z - T.value q z‖ := norm_sub_le _ _
    _ ≤ B.correctedBound + B.correctionConstant * 1 :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 B.correctionConstant_positive.le))
    _ = B.correctedBound + B.correctionConstant := by rw [mul_one]

/-- A value at most `M`, equal to `w exp (a Z)`, bounds `w` by `M exp (-a Re Z)`. -/
theorem eventually_norm_le_exp_of_bounded {x w Z : ℕ → ℂ} {a M : ℝ} (bound : ∀ᶠ q in atTop, ‖x q‖ ≤ M)
    (eq : ∀ᶠ q in atTop, x q = w q * Complex.exp ((a : ℂ) * Z q)) :
    ∀ᶠ q in atTop, ‖w q‖ ≤ M * Real.exp (-a * (Z q).re) := by
  filter_upwards [bound, eq] with q hq heq
  rw [heq, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul] at hq
  calc ‖w q‖ = ‖w q‖ * Real.exp (a * (Z q).re) * Real.exp (-a * (Z q).re) := by
        rw [mul_assoc, ← Real.exp_add, show a * (Z q).re + -a * (Z q).re = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ M * Real.exp (-a * (Z q).re) := mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le

/-- Along points of the inner terminal domains of a terminal family at a leaf with one exponent `a` at a band `r`
before the last band, placed in the room of a band `j ≤ r` at or below the inner edge of its collar and clear of the
collar of band `j - 1`, the zero-prefix raws of band `j` are eventually at most `M exp (-a Re Z_r)` for one `M`.
No ordinary window and no limit are used. Source: `03-separation.tex:1128–1209`; `04-calculus.tex:588–605`. -/
theorem exists_raw_le_of_single {D : PacketData C} {V : PacketPathSupply C D} {p r : Fin m}
    {last : p.val + 1 = m} {a : ℝ} (T : ControlledTerminalFamily V p (Pi.single r a : Space m) 0 last)
    (sign : Bool) {j : Fin m} (hjr : j ≤ r) (hrp : r < p) (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤
      M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale r (z q)).re) := by
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  exact ⟨M, eventually_norm_le_exp_of_bounded (hM.mono fun q h => h (z q) (domain q))
    (Eventually.of_forall fun q => by
      rw [selects q]
      exact terminalIsolation_value_single (T.isolated q) sign hjr hrp (room q) (below q) (clear q) (coupled q)
        (window q) (raw q))⟩

/-- The same at the leaf with zero prefix and last exponent `a`: the zero-prefix raws of a band `j ≤ p` are
eventually at most `M exp (-a Re Z_p)` for one `M`. Source: `03-separation.tex:1128–1209`; `04-calculus.tex:588–605`. -/
theorem exists_raw_le_of_last {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {a : ℝ} {ell : Space m} (hell : ∀ i : Fin m, i < p → ell i = 0)
    (T : ControlledTerminalFamily V p ell a last) (sign : Bool) {j : Fin m}
    (hj : j ≤ p) (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)‖ ≤
      M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale p (z q)).re) := by
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  exact ⟨M, eventually_norm_le_exp_of_bounded (hM.mono fun q h => h (z q) (domain q))
    (Eventually.of_forall fun q => by
      rw [selects q]
      exact terminalIsolation_value_last hell (T.isolated q) sign hj (room q) (below q) (clear q) (coupled q) (window q)
        (raw q))⟩

#print axioms mem_atoms_sum
#print axioms prefixCoefficients_single
#print axioms eval_normalization_single
#print axioms eval_coupledFormula_single
#print axioms coupledFormula_single_jet
#print axioms mem_coupledClosedInterior_of_clear
#print axioms terminalIsolation_value_single
#print axioms terminalIsolation_value_last
#print axioms eventually_norm_le_exp_of_tendsto
#print axioms eventually_raw_le_of_single
#print axioms eventually_raw_le_of_last
#print axioms exists_terminal_value_bound
#print axioms eventually_norm_le_exp_of_bounded
#print axioms exists_raw_le_of_single
#print axioms exists_raw_le_of_last

end Hilbert16.CleanRoom
