import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivClosure
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveDerivInduction
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Normalizing a decay against the join cost

A deleted child bounded by `K exp (-c V_j)` with the join cost `V_j` is normalized against the band scale: on the owning
fringe `Re Z_j ≤ 2 ε_j V_j`, so once the angle is small against `c` and `V_j` is large against `log K`, the bound is at
most `exp (-κ Re Z_j)` for a fixed `κ`. Along a sequence with angles tending to zero and join costs tending to infinity
this holds eventually. Source: `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology

/-- A decay `K exp (-c V)` is at most `exp (-κ S)` when `0 ≤ S ≤ 2 ε V`, the angle term `max κ 0 * (2 ε)` is at most
`c / 2`, and `2 log K ≤ c V`. -/
theorem le_normalized_of_decay {K c V S κ ε : ℝ} (hK : 0 < K) (hS0 : 0 ≤ S) (hS : S ≤ 2 * ε * V)
    (hε : 0 ≤ ε) (hV : 0 ≤ V) (hκ : max κ 0 * (2 * ε) ≤ c / 2) (large : 2 * Real.log K ≤ c * V) :
    K * Real.exp (-c * V) ≤ Real.exp (-κ * S) := by
  have h1 : K * Real.exp (-c * V) = Real.exp (Real.log K - c * V) := by
    rw [Real.exp_sub, Real.exp_log hK, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rw [h1]
  apply Real.exp_le_exp.mpr
  have h2 : κ * S ≤ max κ 0 * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
  have h3 : max κ 0 * S ≤ max κ 0 * (2 * ε * V) := mul_le_mul_of_nonneg_left hS (le_max_right _ _)
  have h4 : max κ 0 * (2 * ε * V) = max κ 0 * (2 * ε) * V := by ring
  have h5 : max κ 0 * (2 * ε) * V ≤ c / 2 * V := mul_le_mul_of_nonneg_right hκ hV
  nlinarith

/-- Along a sequence with `0 ≤ S_q ≤ 2 ε_q V_q`, angles `ε_q → 0`, join costs `V_q → ∞` and bounded `κ_q`, a decay
`K exp (-c V_q)` is eventually at most `exp (-κ_q S_q)`. -/
theorem eventually_le_normalized {K c : ℝ} (hK : 0 < K) (hc : 0 < c) {V S κ ε : ℕ → ℝ} {κmax : ℝ}
    (hS0 : ∀ q, 0 ≤ S q) (hS : ∀ q, S q ≤ 2 * ε q * V q) (hε : ∀ q, 0 ≤ ε q)
    (hκ : ∀ q, κ q ≤ κmax) (angles : Tendsto ε atTop (𝓝 0)) (far : Tendsto V atTop atTop) :
    ∀ᶠ q in atTop, K * Real.exp (-c * V q) ≤ Real.exp (-κ q * S q) := by
  have hpos : 0 < c / 2 / (2 * (max κmax 0 + 1)) := by positivity
  have small := angles.eventually (gt_mem_nhds hpos)
  have bigV := far.eventually (eventually_ge_atTop (max 0 (2 * Real.log K / c)))
  filter_upwards [small, bigV] with q hq hV
  have hV0 : 0 ≤ V q := (le_max_left _ _).trans hV
  have hlog : 2 * Real.log K ≤ c * V q := by
    have := (le_max_right _ _).trans hV
    rw [div_le_iff₀ hc] at this
    linarith
  refine le_normalized_of_decay hK (hS0 q) (hS q) (hε q) hV0 ?_ hlog
  have hm : max (κ q) 0 ≤ max κmax 0 + 1 := by
    have := max_le_max (hκ q) (le_refl (0 : ℝ))
    linarith
  have hq' : ε q * (2 * (max κmax 0 + 1)) < c / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hq
    exact hq
  have hm0 : 0 ≤ max (κ q) 0 := le_max_right _ _
  nlinarith [hε q]

#print axioms le_normalized_of_decay
#print axioms eventually_le_normalized

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D}
  {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}

/-- Angles of a configuration below `x` bound every angle of the tests of its response by `x`. -/
theorem CoreConfiguration.epsilon_le_of_anglesBelow (c : CoreConfiguration D continuation room words) {x : ℝ}
    (angles : c.AnglesBelow x) (i : c.ι) (j : Fin m) : (c.O.family.test i).geometry.epsilon j ≤ x := by
  have guard := (c.O.family.test i).join_epsilon_guard j
  by_cases hj : j ∈ c.request'.retainedJoins
  · exact guard.trans ((c.working.2.2.2.2.2.1 j).trans (angles.1 j hj))
  · exact guard.trans (angles.2 j hj)

/-- Along configurations with angles below `1 / (q + 1)`, the angles of the tests of the responses at any members and
bands tend to zero. -/
theorem tendsto_epsilon_of_anglesBelow (c : ℕ → CoreConfiguration D continuation room words)
    (angles : ∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) (i : ∀ q, (c q).ι) (j : ℕ → Fin m) :
    Tendsto (fun q => ((c q).O.family.test (i q)).geometry.epsilon (j q)) atTop (𝓝 0) := by
  refine squeeze_zero (fun q => (((c q).O.family.test (i q)).geometry.epsilon_positive (j q)).le)
    (fun q => (c q).epsilon_le_of_anglesBelow (angles q) (i q) (j q)) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms CoreConfiguration.epsilon_le_of_anglesBelow
#print axioms tendsto_epsilon_of_anglesBelow

/-- The normalizing exponents `budget + 2 - a` of the deleted children are bounded uniformly over all configurations
for one choice of words: the transitions of the requests are those of the words or have budget at most `1`, and the
negative children of the zero prefixes form a finite set. -/
theorem exists_kappa_bound (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) :
    ∃ κmax : ℝ, ∀ (c : CoreConfiguration D continuation room words) (p : c.Point),
      ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κmax := by
  classical
  set Bb : ℝ := max 1 ((words.transitions.map (·.budget)).foldr max 0)
  have fin : (⋃ sign : Bool, ⋃ j : Fin m, (C.tree.children sign j 0 ∩ Set.Iic 0)).Finite :=
    Set.finite_iUnion fun sign => Set.finite_iUnion fun j => C.tree.children_left_finite sign j 0 0
  obtain ⟨L, hL⟩ := fin.bddBelow
  refine ⟨Bb + 2 - L, fun c p a ha hneg => ?_⟩
  have hbudget : p.t.budget ≤ Bb := by
    rcases p.selected with h | h
    · have h' : p.t ∈ words.transitions := c.before.transitions ▸ h
      exact (le_foldr_max _ _ (List.mem_map.mpr ⟨p.t, h', rfl⟩)).trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
  have hchild : a ∈ C.tree.children p.t.sign p.t.band p.t.prefixValues :=
    ((((D.plan c.Q).truncation p.t p.ht).exact_terms a).mp ha).1
  rw [p.zero] at hchild
  have hLa : L ≤ a := hL (Set.mem_iUnion.mpr ⟨p.t.sign, Set.mem_iUnion.mpr ⟨p.t.band, ⟨hchild, hneg.le⟩⟩⟩)
  linarith

#print axioms exists_kappa_bound

/-- The decay of the deleted children along sequences: under the hypotheses of `NegativeChildSequences`, the join costs
at the points tend to infinity and eventually the jets of every deleted child along the subwords of the word are at most
`K exp (-c V_j)` with one `K` and one `c > 0`. It is what the chain on a certified family through the points, the
induction on the words and the germs give. Source: `03-separation.tex:1211–1287`; `04-calculus.tex:504–526`. -/
def ChildDecaySequences (D : PacketData C) (continuation : RoomComplexPathSupply C D) (room : Set (ComplexSpace n))
    (words : PacketRequest m n k b) : Prop :=
  ∀ (c : ℕ → CoreConfiguration D continuation room words) (p : ∀ q, (c q).Point),
    (∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1))) →
    (∀ q : ℕ, ForwardTarget (c q).A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q)) →
    ∃ K c₀ : ℝ, 0 < K ∧ 0 < c₀ ∧ Tendsto (fun q => (c q).joinAt (p q)) atTop atTop ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c q).Q).truncation (p q).t (p q).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p q).word →
          ‖(((c q).O.evaluation (p q).i).raw (p q).t.sign
            (PacketLabel.child (p q).t.band (p q).t.prefixValues a)).jet u (p q).z‖ ≤
            K * Real.exp (-c₀ * (c q).joinAt (p q))

/-- Along one sequence of configurations, normalized deleted children from their decay against the join cost.
Source: `04-calculus.tex:504–534`. -/
theorem eventually_normalized_of_decay (c : ℕ → CoreConfiguration D continuation room words)
    (p : ∀ q, (c q).Point) (angles : ∀ q : ℕ, (c q).AnglesBelow (1 / ((q : ℝ) + 1)))
    (scale : ∀ q : ℕ, (c q).scaleAt (p q) ≤ 2 * (c q).epsAt (p q) * (c q).joinAt (p q))
    {K c₀ : ℝ} (hK : 0 < K) (hc : 0 < c₀) (far : Tendsto (fun q => (c q).joinAt (p q)) atTop atTop)
    (small : ∀ᶠ q in atTop, ∀ a ∈ ((D.plan (c q).Q).truncation (p q).t (p q).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p q).word →
          ‖(((c q).O.evaluation (p q).i).raw (p q).t.sign
            (PacketLabel.child (p q).t.band (p q).t.prefixValues a)).jet u (p q).z‖ ≤
            K * Real.exp (-c₀ * (c q).joinAt (p q))) :
    ∀ᶠ q in atTop, (c q).ChildrenNormalized (p q) := by
  obtain ⟨κmax, hκ⟩ := exists_kappa_bound D continuation room words
  have hε := tendsto_epsilon_of_anglesBelow c angles (fun q => (p q).i) (fun q => (p q).t.band)
  have hpos : 0 < c₀ / 2 / (2 * (max κmax 0 + 1)) := by positivity
  have smallε := hε.eventually (gt_mem_nhds hpos)
  have big := far.eventually (eventually_ge_atTop (max 0 (2 * Real.log K / c₀)))
  filter_upwards [small, smallε, big] with q hdec hq hV
  intro a ha hneg u hu
  refine (hdec a ha hneg u hu).trans ?_
  have hV0 : 0 ≤ (c q).joinAt (p q) := (le_max_left _ _).trans hV
  have hlog : 2 * Real.log K ≤ c₀ * (c q).joinAt (p q) := by
    have := (le_max_right _ _).trans hV
    rw [div_le_iff₀ hc] at this
    linarith
  have hz := (p q).hz
  have hS0 : 0 ≤ (c q).scaleAt (p q) :=
    (scale_re_pos_belowSide ((c q).O.family.test (p q).i).geometry hz.1 hz.2.2).le
  have hε0 : 0 ≤ (c q).epsAt (p q) :=
    (((c q).O.family.test (p q).i).geometry.epsilon_positive (p q).t.band).le
  refine le_normalized_of_decay hK hS0 (scale q) hε0 hV0 ?_ hlog
  have hm : max ((p q).t.budget + 2 - a) 0 ≤ max κmax 0 + 1 := by
    have := max_le_max (hκ (c q) (p q) a ha hneg) (le_refl (0 : ℝ))
    linarith
  have hq' : (c q).epsAt (p q) * (2 * (max κmax 0 + 1)) < c₀ / 2 := by
    have h := hq
    change (c q).epsAt (p q) < c₀ / 2 / (2 * (max κmax 0 + 1)) at h
    rw [lt_div_iff₀ (by positivity)] at h
    exact h
  have hm0 : 0 ≤ max ((p q).t.budget + 2 - a) 0 := le_max_right _ _
  nlinarith

#print axioms eventually_normalized_of_decay

/-- Normalized deleted children along sequences from their decay against the join cost.
Source: `04-calculus.tex:504–534`. -/
theorem negativeChildSequences_of_decay (decay : ChildDecaySequences D continuation room words) :
    NegativeChildSequences D continuation room words := by
  intro c p angles targets scale
  obtain ⟨K, c₀, hK, hc, far, small⟩ := decay c p angles targets scale
  exact eventually_normalized_of_decay c p angles scale hK hc far small

#print axioms negativeChildSequences_of_decay

/-- The order bound of the words with a value bound `K exp (-c V)` and symbol factors at most `A exp (δ V)` is at most
`K (1 + A 2 ^ T) ^ T exp (-(c / 2) V)` up to order `T`, once `T δ ≤ c / 2`: the symbol factors have size `exp (o (V))`
against the decay of the values. Source: `04-calculus.tex:513–526`. -/
theorem orderBound_le_half_decay {K c A Y δ V : ℝ} {T r : ℕ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hY0 : 0 ≤ Y)
    (hY : Y ≤ Real.exp (δ * V)) (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hr : r ≤ T) (hTδ : (T : ℝ) * δ ≤ c / 2) :
    orderBound (K * Real.exp (-c * V)) (A * Y) r ≤
      K * (1 + A * 2 ^ T) ^ T * Real.exp (-(c / 2) * V) := by
  have hδV : 0 ≤ δ * V := mul_nonneg hδ hV
  have hAY : A * Y ≤ A * Real.exp (δ * V) := mul_le_mul_of_nonneg_left hY hA
  have h1 := orderBound_le_exp (B := K * Real.exp (-c * V)) (by positivity) (mul_nonneg hA hY0) hA hδV hAY r
  have hbase : (1 + A * 2 ^ r) ^ r ≤ (1 + A * 2 ^ T) ^ T := by
    have h2 : (1 : ℝ) + A * 2 ^ r ≤ 1 + A * 2 ^ T :=
      by gcongr; norm_num
    have h3 : 1 ≤ (1 : ℝ) + A * 2 ^ T := by
      have : 0 ≤ A * 2 ^ T := by positivity
      linarith
    calc (1 + A * 2 ^ r) ^ r ≤ (1 + A * 2 ^ T) ^ r := pow_le_pow_left₀ (by positivity) h2 r
      _ ≤ (1 + A * 2 ^ T) ^ T := pow_le_pow_right₀ h3 hr
  have hexp : Real.exp (-c * V) * Real.exp (r * (δ * V)) ≤ Real.exp (-(c / 2) * V) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hrδ : (r : ℝ) * δ ≤ c / 2 := le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hδ) hTδ
    nlinarith
  calc orderBound (K * Real.exp (-c * V)) (A * Y) r
      ≤ K * Real.exp (-c * V) * (1 + A * 2 ^ r) ^ r * Real.exp (r * (δ * V)) := h1
    _ = K * (1 + A * 2 ^ r) ^ r * (Real.exp (-c * V) * Real.exp (r * (δ * V))) := by ring
    _ ≤ K * (1 + A * 2 ^ T) ^ T * Real.exp (-(c / 2) * V) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hbase hK) hexp (by positivity) (by positivity)

#print axioms orderBound_le_half_decay

open Hilbert16.OwningSymbols in
/-- The jets of the start labels of the closure decay at half the rate of the values: with value bounds `K exp (-c V)`
at the labels of the graded closure for every history of length at most `T` and symbol jets at most `exp (δ V)` with
`T δ ≤ c / 2`, the jets of order at most `T` at the start labels are at most `K (1 + A 2 ^ T) ^ T exp (-(c / 2) V)`
with one factor `A` chosen before the point. Source: `04-calculus.tex:504–526`. -/
theorem exists_germJet_decay_on_closure {Tag : Type} {F : FlagSignature m k} {b : Space n}
    (V : List (ComplexDerivativeSlot (n + k)) → PacketAtlas Tag F n b)
    (S : List (ComplexDerivativeSlot (n + k)) → ComplexDerivativeSlot (n + k) → Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (N₀ : Set (PacketLabel m)) (finite : N₀.Finite) (T : ℕ)
    (deriv : ∀ v s α, (V (s :: v)).raw sign α = derivRaw (V v) (S v s) p π s sign α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : Tag) (x : ComplexSpace (n + k)) (K c δ Vx : ℝ), 0 ≤ K → 0 ≤ δ → 0 ≤ Vx →
      (T : ℝ) * δ ≤ c / 2 →
      (∀ v s, v.length + 1 ≤ T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        Nonempty (RepresentativeAt ((V (s :: v)).raw sign α) t x)) →
      (∀ v, v.length < T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        reachableRawPrefix (V v).tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2) →
      (∀ v, v.length < T → ∀ s, ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0, ∀ q : Fin m,
        q.val < α.1.val →
        ∀ idx : RawProductIndex (weightFamily (V v) p π q) (prefixFamily (S v s q) q 0) sign α.1 α.2,
          UnderPrefix q 0 ⟨α.1, idx.val.2⟩ → ∀ u : List (ComplexDerivativeSlot (n + k)), u.length < T →
            ‖germJet ((S v s q).raw sign ⟨α.1, idx.val.2⟩) t x u‖ ≤ Real.exp (δ * Vx)) →
      (∀ v, v.length ≤ T → ∀ α ∈ gradedClosure (liveFiberLabels V S p π sign T) N₀ T 0,
        ‖germJet ((V v).raw sign α) t x []‖ ≤ K * Real.exp (-c * Vx)) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ T → ∀ α ∈ N₀,
        ‖germJet ((V []).raw sign α) t x w‖ ≤ K * (1 + A * 2 ^ T) ^ T * Real.exp (-(c / 2) * Vx) := by
  obtain ⟨A, hA, bound⟩ := norm_germJet_le_on_closure V S p π sign N₀ finite T deriv
  refine ⟨A, hA, fun t x K c δ Vx hK hδ hV hTδ rep reach hY base w hw α hα => ?_⟩
  have h := bound t x (K * Real.exp (-c * Vx)) (Real.exp (δ * Vx)) (by positivity) (Real.exp_pos _).le rep reach hY
    base [] w (by simpa using hw) α hα
  exact h.trans (orderBound_le_half_decay hK hA (Real.exp_pos _).le le_rfl hδ hV hw hTδ)

#print axioms exists_germJet_decay_on_closure

end Hilbert16.CleanRoom
