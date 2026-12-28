import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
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
import Hilbert16.CleanRoom.Calculus.PositiveFreeLeaf
import Hilbert16.CleanRoom.Calculus.PositiveInsidePoint
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The raw at a prefix from a terminal family at a leaf with that prefix

At a leaf whose exponents vanish from a band `j` to the last band, the coupled piece of band `j` is the raw of band `j`
at the prefix of the leaf, with normalization one; with a last exponent `a` the terminal normalizer is `exp (a Z_p)`,
by the free identity of the determination of band `j`. So the bounded terminal values of such a leaf bound the raw at
the prefix by a constant times `exp (-a Re Z_p)` at points clear of the previous collar. For a lexicographically
negative prefix the leaf is negative for every last exponent, so its subtree is zero and `a` may be taken as large as
needed: the raws at negative prefixes decay faster than any fixed exponential of the last scale.
Source: `03-separation.tex:270–294,1128–1209`; `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The coupled formula of band `j` at a leaf whose exponents vanish on the bands from `j` to `p` is the raw of band `j`
at the prefix of the leaf. -/
theorem eval_coupledFormula_prefix (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) {j p : Fin m}
    {ell : Space m} (later : ∀ i, j ≤ i → i < p → ell i = 0) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell : PacketFormula C).eval v x =
      v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x := by
  have hexp : (fun i => if j ≤ i ∧ i < p then ell i else 0) = (0 : Space m) := by
    funext i
    split_ifs with h
    · exact later i h.1 h.2
    · rfl
  change v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x *
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0) :
      PacketFormula C).eval v x = _
  rw [hexp, eval_normalization_zero, mul_one]

/-- A formula evaluation of the coupled piece of band `j` at such a leaf has, at a point of its domain, the value of
the raw of band `j` at the prefix of the leaf. Source: `03-separation.tex:270–294`. -/
theorem coupledFormula_prefix_jet {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {sign : Bool} {j p : Fin m} {ell : Space m} (later : ∀ i, j ≤ i → i < p → ell i = 0) {D : Set ℂ}
    (V : FormulaEvaluation E (coupledFormula sign j p ell) D) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := by
  obtain ⟨W, v, _, hxW, hatoms, _, hjet⟩ := V.local_formula z hz
  have hmem : (PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ : PacketAtom C) ∈
      (coupledFormula sign j p ell : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩] ++ _
    exact List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨r, htag, hW, heq⟩ := hatoms _ hmem
  have hdom : z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ := V.atom_domains _ hmem hz
  rw [hjet []]
  change (coupledFormula sign j p ell : PacketFormula C).eval v (T.input z) = _
  rw [eval_coupledFormula_prefix v sign later, heq hxW]
  exact (evaluation_jet_at_representative (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) hdom
    ⟨r, hW hxW, htag⟩ []).symm

/-- The terminal value of a leaf whose exponents vanish from a band `j` to the last band, with last exponent `a`, at a
point of the room of band `j` at or below the inner edge of its collar and clear of the collar of band `j - 1`, is the
raw of band `j` at the prefix of the leaf times `exp (a Z_p)`. Source: `03-separation.tex:270–294,1128–1147`. -/
theorem terminalIsolation_value_prefix {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {ell : Space m} {a : ℝ} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G a} (I : TerminalIsolation G a last earlier) (sign : Bool) {j : Fin m}
    (hj : j ≤ p) (later : ∀ i, j ≤ i → i < p → ell i = 0) {z : ℂ}
    (room : z ∈ (I.next.test.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    I.value sign z = ((I.next.evaluation ()).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp ((a : ℂ) * (I.next.test.geometry.determination sign j).scale p z) := by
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
    coupledFormula_prefix_jet later ((I.next.coupled.packet () sign).piece j hj) ⟨room, raw⟩, hfree]

#print axioms eval_coupledFormula_prefix
#print axioms coupledFormula_prefix_jet
#print axioms terminalIsolation_value_prefix

/-- Along points of the inner terminal domains of a terminal family at a leaf whose exponents vanish from a band `j` to
the last band, with last exponent `a`, placed in the room of band `j` at or below the inner edge of its collar and clear
of the collar of band `j - 1`, the raws of band `j` at the prefix of the leaf are eventually at most `M exp (-a Re Z_p)`
for one `M`. No ordinary window and no limit are used. Source: `03-separation.tex:1128–1209`;
`04-calculus.tex:504–534`. -/
theorem exists_raw_le_of_prefix {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m}
    {last : p.val + 1 = m} {ell : Space m} {a : ℝ} (T : ControlledTerminalFamily V p ell a last) (sign : Bool)
    {j : Fin m} (hj : j ≤ p) (later : ∀ i, j ≤ i → i < p → ell i = 0) (z : ℕ → ℂ)
    (domain : ∀ q, z q ∈ T.domain q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] (z q)‖ ≤
        M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale p (z q)).re) := by
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  exact ⟨M, eventually_norm_le_exp_of_bounded (hM.mono fun q h => h (z q) (domain q))
    (Eventually.of_forall fun q => by
      rw [selects q]
      exact terminalIsolation_value_prefix (T.isolated q) sign hj later (room q) (below q) (clear q) (coupled q)
        (window q) (raw q))⟩

#print axioms exists_raw_le_of_prefix

/-- The coupled formula of band `j` at a leaf whose exponents from `j` to `p` are one entry `a` at a band `r` with
`j ≤ r < p` is the raw of band `j` at the prefix of the leaf times `exp (a exp L_r)`. -/
theorem eval_coupledFormula_prefix_single (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool)
    {j p r : Fin m} (hjr : j ≤ r) (hrp : r < p) {a : ℝ} {ell : Space m}
    (later : ∀ i, j ≤ i → i < p → ell i = (Pi.single r a : Space m) i) (x : ComplexSpace (n + k)) :
    (coupledFormula sign j p ell : PacketFormula C).eval v x =
      v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x *
        Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign j r) x)) := by
  have hexp : (fun i => if j ≤ i ∧ i < p then ell i else 0) = (Pi.single r a : Space m) := by
    funext i
    by_cases hi : j ≤ i ∧ i < p
    · rw [if_pos hi, later i hi.1 hi.2]
    · rw [if_neg hi]
      have hne : i ≠ r := fun h => hi ⟨h ▸ hjr, h ▸ hrp⟩
      simp [hne]
  change v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) x *
    (PacketFormula.normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0) :
      PacketFormula C).eval v x = _
  rw [hexp, eval_normalization_single]

/-- A formula evaluation of the coupled piece of band `j` at such a leaf has, at a point of its domain, the raw of band
`j` at the prefix of the leaf times `exp (a Z_r)`. Source: `03-separation.tex:270–294`. -/
theorem coupledFormula_prefix_single_jet {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j p r : Fin m} (hjr : j ≤ r) (hrp : r < p) {a : ℝ} {ell : Space m}
    (later : ∀ i, j ≤ i → i < p → ell i = (Pi.single r a : Space m) i) {D : Set ℂ}
    (V : FormulaEvaluation E (coupledFormula sign j p ell) D) {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp ((a : ℂ) * (T.geometry.determination sign j).scale r z) := by
  obtain ⟨W, v, _, hxW, hatoms, _, hjet⟩ := V.local_formula z hz
  have hraw : (PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩ : PacketAtom C) ∈
      (coupledFormula sign j p ell : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩] ++ _
    exact List.mem_append_left _ (List.mem_singleton_self _)
  have hlog : (PacketAtom.logarithm sign j r : PacketAtom C) ∈
      (coupledFormula sign j p ell : PacketFormula C).atoms := by
    change _ ∈ [PacketAtom.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩] ++
      (PacketFormula.sum (List.ofFn (fun i : Fin m => (PacketFormula.mul
        (.constant ((((fun i => if j ≤ i ∧ i < p then ell i else 0) i : ℝ)) : ℂ))
        (.exp (.atom (.logarithm sign j i))) : PacketFormula C)))).atoms
    refine List.mem_append_right _ (mem_atoms_sum (List.mem_ofFn.mpr ⟨r, rfl⟩) ?_)
    change _ ∈ ([] : List (PacketAtom C)) ++ [PacketAtom.logarithm sign j r]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨rr, htag, hW, heq⟩ := hatoms _ hraw
  obtain ⟨rl, htagl, hWl, heql⟩ := hatoms _ hlog
  have hdom : z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ := V.atom_domains _ hraw hz
  have hroom : z ∈ (T.geometry.room sign j).domain := V.atom_domains _ hlog hz
  have hrv : v (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) (T.input z) =
      (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z :=
    (heq hxW).trans (evaluation_jet_at_representative (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) hdom
      ⟨rr, hW hxW, htag⟩ []).symm
  have hlv : v (.logarithm sign j r) (T.input z) = (T.geometry.determination sign j).logarithm r z :=
    ((heql hxW).trans
      (evaluation_jet_at_representative (E.logarithm sign j r) hroom ⟨rl, hWl hxW, htagl⟩ []).symm).trans
      (E.logarithm_identity sign j r z hroom)
  rw [hjet []]
  change (coupledFormula sign j p ell : PacketFormula C).eval v (T.input z) = _
  rw [eval_coupledFormula_prefix_single v sign hjr hrp later, hrv, hlv]
  rfl

/-- The terminal value of a leaf whose exponents from a band `j` to the last band are one entry `a` at a band `r` with
`j ≤ r < p`, with last exponent zero, at a point of the room of band `j` at or below the inner edge of its collar and
clear of the collar of band `j - 1`, is the raw of band `j` at the prefix of the leaf times `exp (a Z_r)`.
Source: `03-separation.tex:270–294,1128–1147`. -/
theorem terminalIsolation_value_prefix_single {D : PacketData C} {V : PacketPathSupply C D} {p r : Fin m}
    {last : p.val + 1 = m} {ell : Space m} {G : SelectedCoupledPrefix V p ell}
    {earlier : EarlierTerminalZero G 0} (I : TerminalIsolation G 0 last earlier) (sign : Bool) {j : Fin m}
    (hjr : j ≤ r) (hrp : r < p) {a : ℝ} (later : ∀ i, j ≤ i → i < p → ell i = (Pi.single r a : Space m) i) {z : ℂ}
    (room : z ∈ (I.next.test.geometry.room sign j).domain)
    (below : j < p → signedHeight sign z ≤ (I.next.test.geometry.room sign j).good z.re -
      (I.next.test.geometry.room sign j).collarWidth z.re)
    (clear : ∀ h : 0 < j.val, z ∉ (I.next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (domain : z ∈ coupledDomain I.next.test.geometry sign p)
    (window : I.next.test.InWindow I.next.coupled.bounds.threshold z.re)
    (raw : z ∈ (I.next.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    I.value sign z = ((I.next.evaluation ()).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp ((a : ℂ) * (I.next.test.geometry.determination sign j).scale r z) := by
  have hj : j ≤ p := le_trans hjr hrp.le
  rw [I.value_formula, I.normalizer_formula]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [coupled_value_eq_piece_of_closedInterior (I.next.coupled.packet () sign) j hj
    (mem_coupledClosedInterior_of_clear _ sign j p room below clear) domain window]
  exact coupledFormula_prefix_single_jet hjr hrp later ((I.next.coupled.packet () sign).piece j hj) ⟨room, raw⟩

/-- The same bound as `exists_raw_le_of_prefix` at a leaf whose exponents from `j` to the last band are one entry `a`
at a band `r` with `j ≤ r < p`: the raws at the prefix are eventually at most `M exp (-a Re Z_r)`.
Source: `03-separation.tex:1128–1209`; `04-calculus.tex:504–534`. -/
theorem exists_raw_le_of_prefix_single {D : PacketData C} {V : PacketPathSupply C D} {p r : Fin m}
    {last : p.val + 1 = m} {ell : Space m} (T : ControlledTerminalFamily V p ell 0 last) (sign : Bool) {j : Fin m}
    (hjr : j ≤ r) (hrp : r < p) {a : ℝ} (later : ∀ i, j ≤ i → i < p → ell i = (Pi.single r a : Space m) i)
    (z : ℕ → ℂ) (domain : ∀ q, z q ∈ T.domain q)
    (selects : ∀ q, T.value q (z q) = (T.isolated q).value sign (z q))
    (room : ∀ q, z q ∈ ((T.isolated q).next.test.geometry.room sign j).domain)
    (below : ∀ q, j < p → signedHeight sign (z q) ≤ ((T.isolated q).next.test.geometry.room sign j).good (z q).re -
      ((T.isolated q).next.test.geometry.room sign j).collarWidth (z q).re)
    (clear : ∀ q, ∀ h : 0 < j.val,
      z q ∉ ((T.isolated q).next.test.geometry.room sign ⟨j.val - 1, by omega⟩).collar)
    (coupled : ∀ q, z q ∈ coupledDomain (T.isolated q).next.test.geometry sign p)
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :
    ∃ M : ℝ, ∀ᶠ q in atTop,
      ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] (z q)‖ ≤
        M * Real.exp (-a * (((T.isolated q).next.test.geometry.determination sign j).scale r (z q)).re) := by
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  exact ⟨M, eventually_norm_le_exp_of_bounded (hM.mono fun q h => h (z q) (domain q))
    (Eventually.of_forall fun q => by
      rw [selects q]
      exact terminalIsolation_value_prefix_single (T.isolated q) sign hjr hrp later (room q) (below q) (clear q)
        (coupled q) (window q) (raw q))⟩

#print axioms eval_coupledFormula_prefix_single
#print axioms coupledFormula_prefix_single_jet
#print axioms terminalIsolation_value_prefix_single
#print axioms exists_raw_le_of_prefix_single

/-- An exponent whose first nonzero coordinate is negative has a zero coefficient in a positive packet. -/
theorem coeff_eq_zero_of_first_negative (positive : C.tree.array.IsPositive) (sign : Bool)
    (ν : Retest.FlagExponent m) (r : Fin m) (zeros : ∀ i < r, exponentCoordinates m ν i = 0)
    (negative : exponentCoordinates m ν r < 0) : (C.tree.array sign).coeff ν = 0 := by
  have lower := exponentOfCoordinates_lt_of_first_difference (exponentCoordinates m ν) 0 r
    (fun i hi => by rw [zeros i hi, Pi.zero_apply]) (by rw [Pi.zero_apply]; exact negative)
  exact positive sign ν (by simpa only [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] using lower)

/-- In a positive packet, every earlier child of a leaf whose first nonzero coordinate is negative has a zero
subtree: below that coordinate the earlier children are negative children of zero prefixes, and from it on the prefix
is already negative. Source: `04-calculus.tex:494–537`. -/
theorem earlier_zeroSubtree_of_first_negative (positive : C.tree.array.IsPositive) {ν : Retest.FlagExponent m}
    (r : Fin m) (zeros : ∀ i < r, exponentCoordinates m ν i = 0) (negative : exponentCoordinates m ν r < 0)
    (p : Fin m) (a : ℝ) (ha : a < exponentCoordinates m ν p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) a) := by
  intro sign ν' extension
  set e := exponentCoordinates m ν with he
  have coord : ∀ i : Fin m, i < p → exponentCoordinates m ν' i = e i := fun i hi => by
    have hi' : i.val < p.val := hi
    have member := extension (⟨i.val, by omega⟩ : Fin (p.val + 1))
    change exponentCoordinates m ν' i =
      (Fin.snoc (prefixCoefficients e p) a : Space (p.val + 1)) ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
    rw [Fin.snoc_castSucc] at member
    exact member
  have coordp : exponentCoordinates m ν' p = a := by
    have active := extension (Fin.last p.val)
    change exponentCoordinates m ν' p = (Fin.snoc (prefixCoefficients e p) a : Space (p.val + 1))
      (Fin.last p.val) at active
    rw [Fin.snoc_last] at active
    exact active
  rcases lt_trichotomy r p with hrp | rfl | hpr
  · exact coeff_eq_zero_of_first_negative positive sign ν' r
      (fun i hi => (coord i (lt_trans hi hrp)).trans (zeros i hi)) (by rw [coord r hrp]; exact negative)
  · exact coeff_eq_zero_of_first_negative positive sign ν' r (fun i hi => (coord i hi).trans (zeros i hi))
      (by rw [coordp]; linarith)
  · exact coeff_eq_zero_of_first_negative positive sign ν' p
      (fun i hi => (coord i hi).trans (zeros i (lt_trans hi hpr)))
      (by rw [coordp]; have := zeros p hpr; linarith)

#print axioms coeff_eq_zero_of_first_negative
#print axioms earlier_zeroSubtree_of_first_negative

end Hilbert16.CleanRoom
