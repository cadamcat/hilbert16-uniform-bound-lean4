import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveGaps
import Hilbert16.CleanRoom.Calculus.TerminalEarlierFold
import Hilbert16.Separation.UniformFamilies
/-! # Angles and rates for the ordered finite child isolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

/-- For a fixed finite set of children, choose a positive angle and
precision at each child. The angle leaves enough of each earlier child's
precision to pay its weight. The contribution of the earlier children and the local positive rate may
both depend on the selected angle.
Source: `03-separation.tex:1053–1102,1378–1380`; `04-calculus.tex:504–534`. -/
theorem exists_childIsolationRates_of_positive (children : Finset ℝ) (cap : ℝ → ℝ)
    (localRate : ℝ → ℝ → ℝ → ℝ) (cap0 : ∀ a, 0 < cap a)
    (local0 : ∀ a ε κ, 0 < ε → 0 < κ → 0 < localRate a ε κ) :
    ∃ angle rate priorRate : ℝ → ℝ,
      (∀ a ∈ children, 0 < angle a ∧ angle a ≤ cap a ∧ 0 < rate a ∧ 0 < priorRate a ∧
        rate a ≤ localRate a (angle a) (priorRate a)) ∧
      ∀ a ∈ children, ∀ c ∈ children, c < a →
        2 * angle a ≤ angle c ∧ 4 * (a - c) * angle a ≤ rate c ∧ rate a ≤ rate c / 2 ∧ priorRate a ≤ rate c / 2 := by
  classical
  induction children using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, by simp, by simp⟩
  | insert a rest before ih =>
    obtain ⟨angle, rate, priorRate, prior, earlier⟩ := ih
    let ask (c : rest) : ℝ := min (angle c.val / 2) (rate c.val / (4 * (a - c.val)))
    have ask0 (c : rest) : 0 < ask c :=
      lt_min (half_pos (prior c.val c.property).1)
        (div_pos (prior c.val c.property).2.2.1 (mul_pos (by norm_num) (sub_pos.mpr (before c.val c.property))))
    obtain ⟨ε, ε0, εLe⟩ := exists_pos_le_of_finite ask ask0
    let θ := min ε (cap a)
    have θ0 : 0 < θ := lt_min ε0 (cap0 a)
    obtain ⟨κ, κ0, κLe⟩ := exists_pos_le_of_finite (fun c : rest => rate c.val / 2)
      (fun c => half_pos (prior c.val c.property).2.2.1)
    let r := min κ (localRate a θ κ)
    have r0 : 0 < r := lt_min κ0 (local0 a θ κ θ0 κ0)
    refine ⟨Function.update angle a θ, Function.update rate a r, Function.update priorRate a κ, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with same | inOld
      · subst t
        simpa only [Function.update_self] using
          (show 0 < θ ∧ θ ≤ cap a ∧ 0 < r ∧ 0 < κ ∧ r ≤ localRate a θ κ from
            ⟨θ0, min_le_right _ _, r0, κ0, min_le_right _ _⟩)
      · have diff : t ≠ a := ne_of_lt (before t inOld)
        simpa only [Function.update_of_ne diff] using prior t inOld
    · intro t ht c hc ct
      rcases Finset.mem_insert.mp ht with same | tOld
      · subst t
        have cOld := (Finset.mem_insert.mp hc).resolve_left (ne_of_lt ct)
        have below := (min_le_left ε (cap a)).trans (εLe ⟨c, cOld⟩)
        have first := below.trans (min_le_left (angle c / 2) (rate c / (4 * (a - c))))
        have second := below.trans (min_le_right (angle c / 2) (rate c / (4 * (a - c))))
        rw [Function.update_self, Function.update_self, Function.update_self,
          Function.update_of_ne (ne_of_lt ct), Function.update_of_ne (ne_of_lt ct)]
        refine ⟨by linarith, ?_, (min_le_left _ _).trans (κLe ⟨c, cOld⟩), κLe ⟨c, cOld⟩⟩
        rw [mul_comm (4 * (a - c)) θ]
        exact (le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr ct))).mp second
      · have cOld : c ∈ rest := (Finset.mem_insert.mp hc).resolve_left (fun eq => ((before t tOld).asymm (eq ▸ ct)))
        have htNe := ne_of_lt (before t tOld)
        have hcNe := ne_of_lt (before c cOld)
        simpa only [Function.update_of_ne htNe, Function.update_of_ne hcNe] using earlier t tOld c cOld ct

/-- For a fixed finite set of children, choose a positive angle and
precision at each child. The angle leaves enough of each earlier child's
precision to pay its weight. The new precision is bounded by the local
linear rate and by half of every earlier precision.
Source: `03-separation.tex:1053–1102,1378–1380`; `04-calculus.tex:504–534`. -/
theorem exists_childIsolationRates (children : Finset ℝ) (cap slope : ℝ → ℝ)
    (cap0 : ∀ a, 0 < cap a) (slope0 : ∀ a, 0 < slope a) :
    ∃ angle rate : ℝ → ℝ,
      (∀ a ∈ children, 0 < angle a ∧ angle a ≤ cap a ∧ 0 < rate a ∧ rate a ≤ slope a * angle a) ∧
      ∀ a ∈ children, ∀ c ∈ children, c < a →
        2 * angle a ≤ angle c ∧ 4 * (a - c) * angle a ≤ rate c ∧ rate a ≤ rate c / 2 := by
  obtain ⟨angle, rate, _, within, earlier⟩ := exists_childIsolationRates_of_positive children cap
    (fun a ε _ => slope a * ε) cap0 (fun a _ _ ε0 _ => mul_pos (slope0 a) ε0)
  refine ⟨angle, rate, ?_, ?_⟩
  · intro a ha
    obtain ⟨angle0, hcap, rate0, _, hrate⟩ := within a ha
    exact ⟨angle0, hcap, rate0, hrate⟩
  · intro a ha c hc order
    obtain ⟨boundAngle, boundRate, rateLe, _⟩ := earlier a ha c hc order
    exact ⟨boundAngle, boundRate, rateLe⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- The selected earlier child upgrades can be retained together on one
cofinal tail. The angle and precision floors persist when an intermediate
upgrade passes to a smaller family.
Source: `03-separation.tex:1065–1102,1336–1427`. -/
theorem earlierUpgrades_with_rates_on_tail (a : ℝ) (angle rate : ℝ → ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ P : UniformPrefixFamily D p ell,
      ∀ U : UniformEarlierUpgrades P c,
        (∀ t (ht : t ∈ earlierChildSet C p ell c), angle t ≤ (U t ht).epsilon ∧ rate t ≤ (U t ht).precision) →
        ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (V : UniformChildUpgrade Q c),
          UniformPrefixTail P Q N ∧ angle c ≤ V.epsilon ∧ rate c ≤ V.precision)
    (P : UniformPrefixFamily D p ell) :
    ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades Q a),
      UniformPrefixTail P Q N ∧ ∀ c (hc : c ∈ earlierChildSet C p ell a),
        angle c ≤ (U c hc).epsilon ∧ rate c ≤ (U c hc).precision := by
  classical
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have key_iff (c : ℝ) : c ∈ keys ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let closed (s : Finset ℝ) := ∀ c ∈ s, ∀ t ∈ keys, t < c → t ∈ s
  let done (s : Finset ℝ) := ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell)
    (U : ∀ c ∈ s, UniformChildUpgrade Q c),
      UniformPrefixTail P Q N ∧ ∀ c (hc : c ∈ s), angle c ≤ (U c hc).epsilon ∧ rate c ≤ (U c hc).precision
  have fold : ∀ s : Finset ℝ, s ⊆ keys → closed s → done s := by
    intro s
    induction s using Finset.induction_on_max with
    | empty =>
      intro _ _
      exact ⟨0, P, fun c hc => (Finset.notMem_empty c hc).elim, UniformPrefixTail.refl P,
        fun c hc => (Finset.notMem_empty c hc).elim⟩
    | insert c s before ih =>
      intro subset down
      have hc : c ∈ keys := subset (Finset.mem_insert_self _ _)
      have smallSubset : s ⊆ keys := fun _ h => subset (Finset.mem_insert_of_mem h)
      have smallDown : closed s := by
        intro x hx t ht htx
        have mem := down x (Finset.mem_insert_of_mem hx) t ht htx
        rcases Finset.mem_insert.mp mem with rfl | inOld
        · exact ((before x hx).asymm htx).elim
        · exact inOld
      obtain ⟨N, Q, U, tail, bounds⟩ := ih smallSubset smallDown
      have needed (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ s := by
        have tKey : t ∈ keys := (key_iff t).mpr ⟨ht.1, Set.mem_Iio.mpr
          (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp ((key_iff c).mp hc).2))⟩
        have old := down c (Finset.mem_insert_self _ _) t tKey ht.2
        exact (Finset.mem_insert.mp old).resolve_left (ne_of_lt ht.2)
      obtain ⟨M, T, V, next, bound⟩ := step c ((key_iff c).mp hc) Q (fun t ht => U t (needed t ht))
        (fun t ht => bounds t (needed t ht))
      have restricted (t : ℝ) (ht : t ∈ s) : ∃ W : UniformChildUpgrade T t,
          W.precision = (U t ht).precision ∧ W.epsilon = (U t ht).epsilon := by
        obtain ⟨W, precision, epsilon, _⟩ := next.upgrade (U t ht)
        exact ⟨W, precision, epsilon⟩
      choose former precision epsilon using restricted
      let all (t : ℝ) (ht : t ∈ insert c s) : UniformChildUpgrade T t := by
        by_cases eq : t = c
        · exact eq.symm ▸ V
        · exact former t ((Finset.mem_insert.mp ht).resolve_left eq)
      refine ⟨M + N, T, all, tail.trans next, ?_⟩
      intro t ht
      dsimp [all]
      split_ifs with h
      · subst t
        exact bound
      · rw [precision, epsilon]
        exact bounds _ _
  obtain ⟨N, Q, U, tail, bounds⟩ := fold keys (fun _ h => h) (fun _ _ _ ht _ => ht)
  exact ⟨N, Q, fun c hc => U c ((key_iff c).mpr hc), tail, fun c hc => bounds c ((key_iff c).mpr hc)⟩

#print axioms exists_childIsolationRates
#print axioms earlierUpgrades_with_rates_on_tail

end Hilbert16.CleanRoom
