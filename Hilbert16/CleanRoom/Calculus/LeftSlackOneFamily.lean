import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackDependent
import Hilbert16.CleanRoom.Calculus.LeftSlackExplicitCap
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackRules
import Hilbert16.CleanRoom.Calculus.LeftSlackSums
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The left slack of one family

On one controlled family whose consecutive gaps are at least one after the common starts, every consecutive gap is read a
fixed step before the columns past the working anchors, node by node from the last one: a free gap is a chain, read with
the factor `e^{-c}`, or a cap, read through the growth of its child; a free node before a dependent one is a tower over
the leading chain; after a dependent node the gap beats the exponential of its leading child, by the block shape when
free nodes come first, and by the first nonzero difference of the rows after two dependent nodes, a negative or zero
difference being excluded at the column itself. The backgrounds are bounded by the common constant of the family. So
every common far threshold is read a fixed step before the columns.
Source: `02-flags.tex:17–71,288–336,389–404`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Finset Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- After the common start the reference backgrounds of a member are bounded by the common constant of the family. -/
theorem background_le (A : ControlledPacketTests F b R ι) {i : ι} {u : ℝ} (s : (A.test i).geometry.commonStart < u)
    (l : Fin m) : |(A.test i).path.referenceBackground u l| ≤ A.commonBound := by
  have h := reference_jet_le A i (t := u) (by rw [← (A.test i).geometry_backstep]; exact s) l (a := 0) (Nat.zero_le _)
  change ‖((A.test i).path.referenceBackground u l : ℂ)‖ ≤ A.commonBound at h
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

section Back

variable (A : ControlledPacketTests F b R ι) (c : ℝ)

/-- A property of the members at a column is read from one common far threshold of rates and gaps there, at the columns
a step `c` and the margin past the cuts. -/
def ReadsBack (Φ : ι → ℝ → Prop) : Prop :=
  ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    ∀ i u, Past A c i u → H.Ready (A.test i).path u → Φ i u

variable {A} {c}

theorem ReadsBack.and {Φ Ψ : ι → ℝ → Prop} (h₁ : ReadsBack A c Φ) (h₂ : ReadsBack A c Ψ) :
    ReadsBack A c fun i u => Φ i u ∧ Ψ i u := by
  obtain ⟨H₁, c₁, r₁⟩ := h₁
  obtain ⟨H₂, c₂, r₂⟩ := h₂
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_, fun i u late ready =>
    ⟨r₁ i u late fun e he => ready e (List.mem_append_left _ he),
      r₂ i u late fun e he => ready e (List.mem_append_right _ he)⟩⟩
  rcases List.mem_append.mp he with h | h
  · exact c₁ e h
  · exact c₂ e h

theorem ReadsBack.mono {Φ Ψ : ι → ℝ → Prop} (h : ReadsBack A c Φ)
    (imp : ∀ i u, Past A c i u → Φ i u → Ψ i u) : ReadsBack A c Ψ := by
  obtain ⟨H, c, r⟩ := h
  exact ⟨H, c, fun i u late ready => imp i u late (r i u late ready)⟩

theorem ReadsBack.trivial (Φ : ι → ℝ → Prop) (h : ∀ i u, Φ i u) : ReadsBack A c Φ :=
  ⟨⟨[]⟩, fun _ he => (List.not_mem_nil he).elim, fun i u _ _ => h i u⟩

theorem ReadsBack.list {α : Type} (l : List α) {Φ : α → ι → ℝ → Prop} (h : ∀ a ∈ l, ReadsBack A c (Φ a)) :
    ReadsBack A c fun i u => ∀ a ∈ l, Φ a i u := by
  induction l with
  | nil => exact ReadsBack.trivial _ fun _ _ a ha => (List.not_mem_nil ha).elim
  | cons a l ih =>
    have head := h a (List.mem_cons.mpr (Or.inl rfl))
    have tail := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    refine (head.and tail).mono fun i u _ both x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact both.1
    · exact both.2 x hx

theorem ReadsBack.all {Φ : Fin m → ι → ℝ → Prop} (h : ∀ j, ReadsBack A c (Φ j)) :
    ReadsBack A c fun i u => ∀ j, Φ j i u :=
  (ReadsBack.list (List.finRange m) fun j _ => h j).mono fun _ _ _ each j => each j (List.mem_finRange j)

theorem ReadsBack.first (e : RateExpression m) (he : RateGapExpression e) (L : ℝ) :
    ReadsBack A c fun i u => L ≤ e.eval (A.test i).path u :=
  ⟨⟨[(e, L)]⟩, fun d hd => by rw [List.mem_singleton] at hd; subst hd; exact he,
    fun i u _ ready => ready _ (List.mem_singleton_self _)⟩

/-- The gaps after a node at the column. -/
theorem ReadsBack.gapsAt (p : Fin m) (G : ℝ) :
    ReadsBack A c fun i u => ∀ j, p < j → G ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog j u := by
  classical
  refine ReadsBack.all fun j => ?_
  by_cases hj : p < j
  · exact (ReadsBack.first (gapComparison p j G).1 (gapComparison_rateGap hj G) G).mono fun i u _ x _ => by
      rwa [gapComparison_eval] at x
  · exact ReadsBack.trivial _ fun _ _ h => (hj h).elim

end Back

section Step

variable {A : ControlledPacketTests F b R ι} {c : ℝ}

/-- One consecutive gap of a family is read a step before the columns, once the later ones are. -/
theorem back_step_using_free (shape : BlockShape F) (nonneg : 0 ≤ c) (short : c < R.backstep)
    (free : ∀ l next : Fin k, (F.freeNode next).val = (F.freeNode l).val + 1 →
      (∀ j : Fin m, (F.freeNode next).val ≤ j.val →
        ∀ L' : ℝ, ReadsBack A c (fun i u => L' ≤ (A.test i).path.referenceLog j (u - c))) →
      LeftControlled A c (gapOf (F.freeNode l) (F.freeNode next)))
    (t : Fin m) (h : t.val + 1 < m)
    (ih : ∀ (t' : Fin m) (h' : t'.val + 1 < m), t.val + 1 ≤ t'.val → LeftControlled A c (gapOf t' ⟨t'.val + 1, h'⟩)) :
    LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) := by
  classical
  intro L
  set e : Fin m := ⟨t.val + 1, h⟩ with he_def
  have te : t < e := show t.val < t.val + 1 by omega
  set M := A.commonBound with hM
  have late : ∀ i u, Past A c i u → (A.test i).geometry.commonStart < u - c :=
    fun i u w => w.sub short
  have lateU : ∀ i u, Past A c i u → (A.test i).geometry.commonStart < u :=
    fun i u w => by linarith [late i u w]
  have pstart : ∀ i v, (A.test i).geometry.commonStart < v → (A.test i).path.start < v :=
    fun i v s => lt_of_le_of_lt (A.test i).geometry.path_start s
  let last : Fin m := ⟨m - 1, by omega⟩
  have isLast : last.val + 1 = m := show m - 1 + 1 = m by omega
  -- the readings a step before
  have tailB : ∀ G : ℝ, ReadsBack A c fun i u => ∀ (t' : Fin m) (h' : t'.val + 1 < m), t.val + 1 ≤ t'.val →
      G ≤ (A.test i).path.referenceLog t' (u - c) - (A.test i).path.referenceLog ⟨t'.val + 1, h'⟩ (u - c) := by
    intro G
    refine ReadsBack.all fun t' => ?_
    by_cases hc : t'.val + 1 < m ∧ t.val + 1 ≤ t'.val
    · exact ReadsBack.mono (ih t' hc.1 hc.2 G) fun _ _ _ x _ _ => x
    · exact ReadsBack.trivial _ fun _ _ h' hs => (hc ⟨h', hs⟩).elim
  have logB : ∀ j : Fin m, t.val + 1 ≤ j.val → ∀ L' : ℝ,
      ReadsBack A c fun i u => L' ≤ (A.test i).path.referenceLog j (u - c) :=
    fun j hj L' => log_controlled_from short (t.val + 1) (fun s hs hle => ih s hs hle) j hj L'
  have gapsB : ∀ j : Fin m, t.val + 1 ≤ j.val → ∀ G : ℝ, ReadsBack A c fun i u =>
      ∀ j', j < j' → G ≤ (A.test i).path.referenceLog j (u - c) - (A.test i).path.referenceLog j' (u - c) := by
    intro j hj G
    refine ReadsBack.all fun j' => ?_
    by_cases lt : j < j'
    · exact ReadsBack.mono (gap_controlled_from short (t.val + 1) (fun s hs hle => ih s hs hle) j j' hj lt G)
        fun _ _ _ x _ => x
    · exact ReadsBack.trivial _ fun _ _ h' => (lt h').elim
  have clockB : ∀ L' : ℝ, ReadsBack A c fun i u => L' ≤ Real.exp (u - c) := by
    intro L'
    refine ReadsBack.mono (clock_controlled short last isLast L') fun i u w x => ?_
    have node : (A.test i).path.smallestNode = last := Fin.ext (by have := (A.test i).path.smallest_last; omega)
    have here : L' ≤ (A.test i).path.referenceLog last (u - c) := x
    rwa [← node, (A.test i).path.smallest_log (u - c) (pstart i _ (late i u w))] at here
  show ReadsBack A c fun i u => L ≤ (A.test i).path.referenceLog t (u - c) - (A.test i).path.referenceLog e (u - c)
  by_cases ht : t ∈ Set.range F.freeNode
  · obtain ⟨l, hl⟩ := ht
    by_cases he : e ∈ Set.range F.freeNode
    · -- a free gap: a chain or a cap
      obtain ⟨next, hnext⟩ := he
      have order : F.freeNode l < F.freeNode next := by rw [hl, hnext]; exact te
      have adjacent : (F.freeNode next).val = (F.freeNode l).val + 1 := by rw [hl, hnext]
      have both := free l next adjacent (by simpa only [hnext] using logB) L
      refine ReadsBack.mono both fun i u _ x => ?_
      have hx : L ≤ (A.test i).path.referenceLog (F.freeNode l) (u - c) -
          (A.test i).path.referenceLog (F.freeNode next) (u - c) := x
      rw [hl, hnext] at hx
      exact hx
    · -- a free node before a dependent one is a tower over the leading chain
      set W := towerWeight F with hW
      set X := max (Real.log (2 * W + 2 * |M| + 1)) (|L| + 1) with hX
      have logsAll : ReadsBack A c fun i u => ∀ j : Fin m, t.val + 1 ≤ j.val →
          X ≤ (A.test i).path.referenceLog j (u - c) := by
        refine ReadsBack.all fun j => ?_
        by_cases hj : t.val + 1 ≤ j.val
        · exact (logB j hj X).mono fun _ _ _ x _ => x
        · exact ReadsBack.trivial _ fun _ _ hj' => (hj hj').elim
      refine (logsAll.and (tailB 0)).mono fun i u w both => ?_
      obtain ⟨logs, tail⟩ := both
      set v := u - c with hv
      have s := late i u w
      obtain ⟨A₀, q, B, tuning, rules⟩ := A.free_rules i
      have rule := rules l
      unfold GlobalFreeNodeRule at rule
      rcases rule with ⟨lastNode, _⟩ | ⟨next, adj, _⟩ | ⟨length, chain, terminal, lenpos, chain0, chainLast, links, rest⟩
      · rw [hl] at lastNode
        omega
      · exact (he ⟨next, Fin.ext (by rw [adj, hl])⟩).elim
      · dsimp only at rest
        obtain ⟨x0pos, _, towerRule⟩ := rest
        have W1 : 1 ≤ W := one_le_towerWeight
        have link (a : ℕ) (ha : a < length) :
            LeadingChild F (chain ⟨a, by omega⟩) (chain ⟨a + 1, by omega⟩) := by
          have := links ⟨a, ha⟩
          have h1 : chain (Fin.castSucc ⟨a, ha⟩) = chain ⟨a, by omega⟩ := congrArg chain (Fin.ext rfl)
          have h2 : chain (Fin.succ ⟨a, ha⟩) = chain ⟨a + 1, by omega⟩ := congrArg chain (Fin.ext rfl)
          rwa [h1, h2] at this
        have after : ∀ (a : ℕ) (ha : a ≤ length), t.val + 1 ≤ (chain ⟨a, by omega⟩).val := by
          intro a
          induction a with
          | zero =>
            intro _
            have : chain ⟨0, by omega⟩ = chain 0 := congrArg chain (Fin.ext rfl)
            rw [this, chain0, hl]
          | succ a iha =>
            intro ha
            have step := (link a (by omega)).2.1
            have prev := iha (by omega)
            have : (chain ⟨a, by omega⟩).val < (chain ⟨a + 1, by omega⟩).val := step
            omega
        have termAfter : t.val + 1 ≤ (F.freeNode terminal).val := by
          have := after length le_rfl
          rwa [show chain ⟨length, by omega⟩ = F.freeNode terminal from by
            rw [← chainLast]; exact congrArg chain (Fin.ext rfl)] at this
        set x := (A.test i).path.referenceLog (F.freeNode terminal) v with hx
        have xX : X ≤ x := logs (F.freeNode terminal) termAfter
        have x1 : |L| + 1 ≤ x := (le_max_right _ _).trans xX
        have xlog : Real.log (2 * W + 2 * |M| + 1) ≤ x := (le_max_left _ _).trans xX
        have claim : ∀ (a : ℕ) (ha : a ≤ length),
            (A.test i).path.referenceLog (chain ⟨length - a, by omega⟩) v ≤ Real.exp^[a] (2 * x) / 2 := by
          intro a
          induction a with
          | zero =>
            intro _
            have : chain ⟨length - 0, by omega⟩ = F.freeNode terminal := by
              rw [← chainLast]
              exact congrArg chain (Fin.ext (show length - 0 = length by omega))
            rw [this, ← hx]
            simp only [Function.iterate_zero, id]
            linarith [abs_nonneg L]
          | succ a iha =>
            intro ha
            have lead := link (length - (a + 1)) (by omega)
            have hs : chain ⟨length - (a + 1) + 1, by omega⟩ = chain ⟨length - a, by omega⟩ :=
              congrArg chain (Fin.ext (show length - (a + 1) + 1 = length - a by omega))
            rw [hs] at lead
            have prev := iha (by omega)
            have sAfter := after (length - a) (by omega)
            have gaps : ∀ j, chain ⟨length - a, by omega⟩ < j →
                0 ≤ (A.test i).path.referenceLog (chain ⟨length - a, by omega⟩) v -
                  (A.test i).path.referenceLog j v := fun j lt =>
              gap_of_consecutive (A.test i).path lt (fun t' h' le => tail t' h' (by omega))
                fun h' => tail _ h' sAfter
            have upper := dependent_le_leading (A.test i).path (pstart i v s) lead gaps (background_le A s _)
            have stepBound := tower_step W1 (by linarith [le_iterate_exp a (2 * x)]) prev
            have weight := mul_le_mul_of_nonneg_right (twice_row_le (F := F) (chain ⟨length - (a + 1), by omega⟩))
              (Real.exp_pos ((A.test i).path.referenceLog (chain ⟨length - a, by omega⟩) v)).le
            rw [Function.iterate_succ_apply']
            linarith [le_abs_self M]
        have top := claim length le_rfl
        have h0 : chain ⟨length - length, by omega⟩ = e := Fin.ext (by
          have : chain ⟨length - length, by omega⟩ = chain 0 := congrArg chain (Fin.ext (by simp))
          rw [this, chain0, hl])
        rw [h0] at top
        have towerEq := tower_real (A.test i).path (pstart i v s) towerRule
        have iter : Real.exp^[length - 1] (Real.exp x ^ 2) = Real.exp^[length] (2 * x) := by
          obtain ⟨p, hp⟩ : ∃ p, length = p + 1 := ⟨length - 1, by omega⟩
          rw [hp, Nat.add_sub_cancel, Function.iterate_succ_apply, sq, ← Real.exp_add, two_mul]
        rw [← hx, iter] at towerEq
        set Y := Real.exp^[length] (2 * x) with hY
        have Ybig : 2 * x ≤ Y := le_iterate_exp length (2 * x)
        have tail0 : 0 < (Real.log (A₀.scale q (F.freeNode l)) -
            ((Real.exp^[length - 1]) (A₀.scale q (F.freeNode terminal) ^ 2)) ^ 2) *
              Real.exp (v - (A.test i).path.anchor) := mul_pos x0pos (Real.exp_pos _)
        rw [← hl, towerEq]
        nlinarith [le_abs_self L, abs_nonneg L]
  · obtain ⟨σ, tσ, cpos, zero⟩ := F.leading t ht
    have lead : LeadingChild F t σ := ⟨ht, tσ, cpos, zero⟩
    have eσ : e ≤ σ := show t.val + 1 ≤ σ.val from tσ
    rcases eσ.lt_or_eq with eσ | eσ
    · by_cases he : e ∈ Set.range F.freeNode
      · -- a dependent node before free nodes up to its leading child: the caps are small
        have free : ∀ j, e ≤ j → j ≤ σ → j ∈ Set.range F.freeNode := fun j h1 h2 => shape t e σ j ht rfl he lead h1 h2
        obtain ⟨U, capped⟩ := A.cap_control t e σ rfl eσ lead free (F.coefficient t σ / 4) (by linarith)
        have σAfter : t.val + 1 ≤ σ.val := show t.val + 1 ≤ σ.val from eσ.le
        refine (((gapsB σ σAfter (Real.log (2 * (rowWeight F t + 1) / F.coefficient t σ))).and
          (clockB (Real.exp U))).and (logB σ σAfter (expLevel (F.coefficient t σ / 4) M L))).mono
          fun i u w both => ?_
        obtain ⟨⟨gaps, clock⟩, large⟩ := both
        have s := late i u w
        have lateU' : U ≤ u - c := Real.exp_le_exp.mp clock
        have back : (A.test i).workingAnchor - R.backstep ≤ u - c := by
          rw [← (A.test i).geometry_backstep]
          exact s.le
        have cap := (capped i (u - c) lateU' back).1
        exact gap_of_block_end (A.test i).path (pstart i _ s) lead gaps (background_le A s t) cap large
      · -- two dependent nodes: the first nonzero difference of their rows
        set S := (univ : Finset (Fin m)).filter fun j => rowDifference F t e j ≠ 0 with hS
        by_cases nonempty : S.Nonempty
        · set p := S.min' nonempty with hp
          have pmem : rowDifference F t e p ≠ 0 := (mem_filter.mp (S.min'_mem nonempty)).2
          have below : ∀ j, j < p → rowDifference F t e j = 0 := by
            intro j hj
            by_contra hne
            exact absurd (S.min'_le j (mem_filter.mpr ⟨mem_univ j, hne⟩)) (not_le.mpr hj)
          have ep : e < p := by
            by_contra hle
            rw [not_lt] at hle
            apply pmem
            simp only [rowDifference]
            rw [zero p (lt_of_le_of_lt hle eσ), F.triangular e p hle]
            ring
          have pAfter : t.val + 1 ≤ p.val := by have : e.val < p.val := ep; omega
          rcases lt_or_gt_of_ne pmem with negative | positive
          · -- negative: the gap at the column itself is negative
            refine ((ReadsBack.gapsAt p (Real.log (2 * (∑ j, |rowDifference F t e j| + 1) / -rowDifference F t e p))).and
              ((ReadsBack.first (.logarithm p) (Or.inl ⟨p, rfl⟩) (expLevel (-rowDifference F t e p / 2) (2 * M) 1)).and
              (ReadsBack.first (gapComparison t e 0).1 (gapComparison_rateGap te 0) 0))).mono fun i u w both => ?_
            obtain ⟨gaps, large, nonneg⟩ := both
            rw [gapComparison_eval] at nonneg
            have s := lateU i u w
            have neg := gap_of_negative_difference (A.test i).path (pstart i u s) ht he below negative gaps
              (background_le A s t) (background_le A s e) large
            exact absurd nonneg (not_le.mpr neg)
          · refine ((gapsB p pAfter (Real.log (2 * (∑ j, |rowDifference F t e j| + 1) / rowDifference F t e p))).and
              (logB p pAfter (expLevel (rowDifference F t e p / 2) (2 * M) L))).mono fun i u w both => ?_
            have s := late i u w
            exact gap_of_positive_difference (A.test i).path (pstart i _ s) ht he below positive both.1
              (background_le A s t) (background_le A s e) both.2
        · have allZero : ∀ j, rowDifference F t e j = 0 := by
            intro j
            by_contra hne
            exact nonempty ⟨j, mem_filter.mpr ⟨mem_univ j, hne⟩⟩
          refine (ReadsBack.first (gapComparison t e (2 * M + 1)).1 (gapComparison_rateGap te _) (2 * M + 1)).mono
            fun i u w x => ?_
          rw [gapComparison_eval] at x
          have s := lateU i u w
          have eq := gap_of_equal_rows (A.test i).path (pstart i u s) ht he allZero (background_le A s t)
            (background_le A s e)
          linarith
    · -- the next node is the leading child
      have leadE : LeadingChild F t e := by rw [eσ]; exact lead
      refine ((gapsB e (show t.val + 1 ≤ t.val + 1 from le_rfl)
        (Real.log (2 * (rowWeight F t + 1) / F.coefficient t e))).and
        (logB e (show t.val + 1 ≤ t.val + 1 from le_rfl) (expLevel (F.coefficient t e / 2) M L))).mono
        fun i u w both => ?_
      have s := late i u w
      exact gap_of_next_leading (A.test i).path (pstart i _ s) leadE both.1 (background_le A s t) both.2

/-- The gap of adjacent free nodes is read before a column using its
chosen tuning and the later child logarithms. -/
theorem adjacentFree_of_explicit (nonneg : 0 ≤ c) (short : c < R.backstep)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (l next : Fin k) (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1)
    (log : ∀ j : Fin m, (F.freeNode next).val ≤ j.val →
      ∀ L' : ℝ, ReadsBack A c (fun i u => L' ≤ (A.test i).path.referenceLog j (u - c))) :
    LeftControlled A c (gapOf (F.freeNode l) (F.freeNode next)) := by
  intro L
  have order : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
  have fraction : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let M := (|L| + 1) / (1 - Real.exp (-1))
  have M0 : 0 < M := div_pos (by positivity) fraction
  have pays : L ≤ (1 - Real.exp (-1)) * M := by
    dsimp [M]
    calc L ≤ |L| + 1 := (le_abs_self L).trans (le_add_of_nonneg_right zero_le_one)
      _ = (1 - Real.exp (-1)) * ((|L| + 1) / (1 - Real.exp (-1))) := by field_simp
  have logs : ReadsBack A c fun i u => ∀ j : Fin m, (F.freeNode next).val ≤ j.val →
      Real.log M / (3 / 4) ≤ (A.test i).path.referenceLog j (u - c) := by
    refine ReadsBack.all fun j => ?_
    by_cases hj : (F.freeNode next).val ≤ j.val
    · exact (log j hj _).mono fun _ _ _ h _ => h
    · exact ReadsBack.trivial _ fun _ _ h => (hj h).elim
  have gap := ReadsBack.first (A := A) (c := c) (gapComparison (F.freeNode l) (F.freeNode next) (M * Real.exp c)).1
    (gapComparison_rateGap order _) (M * Real.exp c)
  have chain := chain_controlledOn A nonneg short order L
  obtain ⟨H, Hrates, atChain⟩ := chain
  have chainRead : ReadsBack A c fun i u => ChainAt (A.test i).path l next →
      L ≤ gapOf (F.freeNode l) (F.freeNode next) (A.test i).path (u - c) :=
    ⟨H, Hrates, fun i u past ready chain => atChain i chain u past ready⟩
  refine ((chainRead.and gap).and logs).mono fun i u past data => ?_
  obtain ⟨⟨chain, laterGap⟩, logsAt⟩ := data
  obtain ⟨anchors, index, B, tuning, rules, _, _, columns, cut⟩ := explicit i
  rcases adjacentRuleCases adjacent (rules l) with rule | ⟨child, x₀, afterChild, positive, xpos, lower, rule⟩
  · exact chain rule
  · have earlier := past.sub short
    have starts := lt_of_le_of_lt (A.test i).geometry.path_start earlier
    have after : (A.test i).path.anchor - B ≤ u - c := by
      rw [← (A.test i).geometry_backstep] at cut
      exact cut.trans earlier.le
    have size := logsAt (F.freeNode child) (by omega : (F.freeNode next).val ≤ (F.freeNode child).val)
    have childBound : M ≤ Real.exp (3 / 4 * (A.test i).path.referenceLog (F.freeNode child) (u - c)) := by
      rw [← Real.exp_log M0]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [gapComparison_eval] at laterGap
    have gapBound : M ≤ Real.exp (-c) *
        ((A.test i).path.referenceLog (F.freeNode l) u - (A.test i).path.referenceLog (F.freeNode next) u) := by
      have := mul_le_mul_of_nonneg_left laterGap (Real.exp_pos (-c)).le
      rwa [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have read := cap_gap_back_of_tuning positive xpos lower (columns child _ starts after) rule starts
      (sub_le_self u nonneg)
    have shift : u - (u - c) = c := by ring
    rw [shift] at read
    exact pays.trans ((mul_le_mul_of_nonneg_left (le_min gapBound childBound) fraction.le).trans read)

/-- One consecutive gap of a family is read a step before the columns, once the later ones are. -/
theorem back_step (shape : BlockShape F) (nonneg : 0 ≤ c) (short : c < R.backstep)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v → (consecutiveFloor m).Ready (A.test i).path v)
    (t : Fin m) (h : t.val + 1 < m)
    (ih : ∀ (t' : Fin m) (h' : t'.val + 1 < m), t.val + 1 ≤ t'.val → LeftControlled A c (gapOf t' ⟨t'.val + 1, h'⟩)) :
    LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) := by
  refine back_step_using_free shape nonneg short (fun l next adjacent _ => ?_) t h ih
  have order : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
  let last : Fin m := ⟨m - 1, by omega⟩
  have isLast : last.val + 1 = m := by dsimp [last]; omega
  have cover : ∀ i, ChainAt (A.test i).path l next ∨ ∃ child, CapAt (A.test i).path l next child := by
    intro i
    obtain ⟨A₀, q, B, tuning, rules⟩ := A.free_rules i
    rcases adjacentRuleCases adjacent (rules l) with chain | ⟨child, x₀, _, tpos, xpos, _, cap⟩
    · exact Or.inl chain
    · exact Or.inr ⟨child, x₀, tuning l, tpos, xpos, cap⟩
  exact LeftControlledOn.cases (chain_controlledOn A nonneg short order)
    (cap_controlledOn A nonneg short floor order adjacent last isLast) cover

/-- Every consecutive gap of a family is read a step before the columns. -/
theorem back_consecutive (shape : BlockShape F) (nonneg : 0 ≤ c) (short : c < R.backstep)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v → (consecutiveFloor m).Ready (A.test i).path v) :
    ∀ (t : Fin m) (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) := by
  suffices ∀ d (t : Fin m), m - 1 - t.val ≤ d → ∀ (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) from
    fun t => this _ t le_rfl
  intro d
  induction d with
  | zero =>
    intro t ht h
    exact absurd h (by omega)
  | succ d ih =>
    intro t ht h
    exact back_step shape nonneg short floor t h fun t' h' le => ih t' (by omega) h'

/-- Every consecutive gap of an explicit family is read a step before
its columns, using the lower tuning already paid at its cut. -/
theorem back_consecutive_of_explicit (shape : BlockShape F) (nonneg : 0 ≤ c) (short : c < R.backstep)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep)) :
    ∀ (t : Fin m) (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) := by
  suffices ∀ d (t : Fin m), m - 1 - t.val ≤ d → ∀ (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩) from
    fun t => this _ t le_rfl
  intro d
  induction d with
  | zero =>
    intro t ht h
    exact absurd h (by omega)
  | succ d ih =>
    intro t ht h
    exact back_step_using_free shape nonneg short (adjacentFree_of_explicit nonneg short explicit) t h
      (fun t' h' le => ih t' (by omega) h')

end Step

#print axioms background_le
#print axioms back_step
#print axioms back_consecutive
#print axioms back_consecutive_of_explicit

end Hilbert16.CleanRoom.LeftSlack
