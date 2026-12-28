import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackDependent
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackRules
import Hilbert16.CleanRoom.Calculus.LeftSlackSums
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Two families on the same free paths, at the same time

Two controlled families whose members have the same free logarithms have the same logarithms at the free nodes. On the
second family the dependent logarithms are the exponential sums of the later ones with the coefficients of the signature,
up to backgrounds bounded by one constant. So every consecutive gap of the second family is read at the same time from one
common far threshold on the first: a free gap is the same; after a dependent node with the next node as leading child the
gap beats the exponential; after a dependent node followed by free nodes up to its leading child the caps of the first
family are small (block shape); after two dependent nodes the first nonzero difference of their rows is positive, since
otherwise the gap of the first family is bounded; before a dependent node a free node is a tower over the leading chain.
Then every logarithm, speed, gap and speed gap of the second family is read so, and every common far threshold of rates
and gaps.
Source: `02-flags.tex:17–71,288–336,389–404`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Finset Hilbert16.Blueprint

variable {m n n' k : ℕ} {F : FlagSignature m k} {b : Space n} {b' : Space n'} {R : PacketRequest m n k b}
  {R' : PacketRequest m n' k b'} {ι : Type}

section Path

variable (P : FreePath F) {v : ℝ}

/-- With the consecutive gaps from a node on nonnegative, its logarithm lies above the clock. -/
theorem clock_le_of_gaps (started : P.start < v) (j : Fin m)
    (gaps : ∀ (t : Fin m) (h : t.val + 1 < m), j.val ≤ t.val →
      0 ≤ P.referenceLog t v - P.referenceLog ⟨t.val + 1, h⟩ v) :
    Real.exp v ≤ P.referenceLog j v := by
  suffices ∀ d (j : Fin m), m - 1 - j.val = d → (∀ (t : Fin m) (h : t.val + 1 < m), j.val ≤ t.val →
      0 ≤ P.referenceLog t v - P.referenceLog ⟨t.val + 1, h⟩ v) → Real.exp v ≤ P.referenceLog j v from
    this _ j rfl gaps
  intro d
  induction d with
  | zero =>
    intro j hj _
    have node : P.smallestNode = j := Fin.ext (by have := P.smallest_last; omega)
    rw [← node, P.smallest_log v started]
  | succ d ih =>
    intro j hj gaps
    have hj' : j.val + 1 < m := by omega
    have next := ih ⟨j.val + 1, hj'⟩ (show m - 1 - (j.val + 1) = d by omega) fun t h le =>
      gaps t h (by have : j.val + 1 ≤ t.val := le; omega)
    have gap := gaps j hj' le_rfl
    linarith

/-- With the consecutive gaps from a node on nonnegative and the first one at least `G`, every later logarithm lies at
least `G` below it. -/
theorem gap_of_consecutive {s j : Fin m} (lt : s < j) {G : ℝ}
    (gaps : ∀ (t : Fin m) (h : t.val + 1 < m), s.val ≤ t.val →
      0 ≤ P.referenceLog t v - P.referenceLog ⟨t.val + 1, h⟩ v)
    (first : ∀ h : s.val + 1 < m, G ≤ P.referenceLog s v - P.referenceLog ⟨s.val + 1, h⟩ v) :
    G ≤ P.referenceLog s v - P.referenceLog j v := by
  suffices ∀ d (j : Fin m), s < j → j.val - s.val - 1 = d → G ≤ P.referenceLog s v - P.referenceLog j v from
    this _ j lt rfl
  intro d
  induction d with
  | zero =>
    intro j lt hd
    have sj : s.val < j.val := lt
    have h : s.val + 1 < m := by have := j.isLt; omega
    have eq : (⟨s.val + 1, h⟩ : Fin m) = j := Fin.ext (show s.val + 1 = j.val by omega)
    have := first h
    rwa [eq] at this
  | succ d ih =>
    intro j lt hd
    have sj : s.val < j.val := lt
    have hp : j.val - 1 < m := by omega
    have lt' : s < (⟨j.val - 1, hp⟩ : Fin m) := show s.val < j.val - 1 by omega
    have prev := ih ⟨j.val - 1, hp⟩ lt' (show j.val - 1 - s.val - 1 = d by omega)
    have h : (⟨j.val - 1, hp⟩ : Fin m).val + 1 < m := show j.val - 1 + 1 < m by omega
    have step := gaps ⟨j.val - 1, hp⟩ h (show s.val ≤ j.val - 1 by omega)
    have eq : (⟨(⟨j.val - 1, hp⟩ : Fin m).val + 1, h⟩ : Fin m) = j := Fin.ext (show j.val - 1 + 1 = j.val by omega)
    rw [eq] at step
    linarith

/-- A dependent logarithm lies below twice the weight of its row times the exponential of its leading child, up to its
background, when the later logarithms lie below that of the child. -/
theorem dependent_le_leading (started : P.start < v) {d s : Fin m} (lead : LeadingChild F d s) {M : ℝ}
    (gaps : ∀ j, s < j → 0 ≤ P.referenceLog s v - P.referenceLog j v) (bg : |P.referenceBackground v d| ≤ M) :
    P.referenceLog d v ≤ 2 * rowWeight F d * Real.exp (P.referenceLog s v) + M := by
  have near := dependent_near_leading P started lead gaps bg
  have coef : F.coefficient d s ≤ rowWeight F d :=
    (le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (F.coefficient d j)) (mem_univ s))
  have upper := (abs_le.mp near).2
  rw [sub_zero] at upper
  have e := Real.exp_pos (P.referenceLog s v)
  have := mul_le_mul_of_nonneg_right coef e.le
  linarith

end Path

/-- One weight for all the rows. -/
def towerWeight (F : FlagSignature m k) : ℝ := 2 * ∑ d, rowWeight F d + 1

theorem one_le_towerWeight : 1 ≤ towerWeight F := by
  have := sum_nonneg fun d (_ : d ∈ (univ : Finset (Fin m))) => rowWeight_nonneg (F := F) d
  unfold towerWeight
  linarith

theorem twice_row_le (d : Fin m) : 2 * rowWeight F d ≤ towerWeight F := by
  have := single_le_sum (fun d (_ : d ∈ (univ : Finset (Fin m))) => rowWeight_nonneg (F := F) d) (mem_univ d)
  unfold towerWeight
  linarith

/-- One step of a tower: past a fixed level, `W e^x + |M|` lies below half of `e^Y` when `x` lies below half of `Y`. -/
theorem tower_step {W M Y x : ℝ} (W1 : 1 ≤ W) (large : 2 * Real.log (2 * W + 2 * |M| + 1) ≤ Y) (hx : x ≤ Y / 2) :
    W * Real.exp x + |M| ≤ Real.exp Y / 2 := by
  have M0 := abs_nonneg M
  have pos : 0 < 2 * W + 2 * |M| + 1 := by linarith
  have zbig : 2 * W + 2 * |M| + 1 ≤ Real.exp (Y / 2) := by
    rw [← Real.log_le_iff_le_exp pos]
    linarith
  have ex : Real.exp x ≤ Real.exp (Y / 2) := Real.exp_le_exp.mpr hx
  have square : Real.exp Y = Real.exp (Y / 2) * Real.exp (Y / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  set z := Real.exp (Y / 2)
  have z1 : 1 ≤ z := by linarith
  rw [square]
  have h1 : W * Real.exp x ≤ W * z := mul_le_mul_of_nonneg_left ex (by linarith)
  have h2 : |M| ≤ |M| * z := le_mul_of_one_le_right M0 z1
  nlinarith

/-- An iterated exponential lies above its argument. -/
theorem le_iterate_exp (a : ℕ) (y : ℝ) : y ≤ Real.exp^[a] y := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    linarith [Real.add_one_le_exp (Real.exp^[a] y)]

section TwoFamilies

variable (A : ControlledPacketTests F b R ι) (A' : ControlledPacketTests F b' R' ι)

/-- A property of the members at a time is read there from one common far threshold of rates and gaps on the first
family, at the times after both common starts. -/
def ReadsSame (Φ : ι → ℝ → Prop) : Prop :=
  ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    ∀ i u, (A.test i).geometry.commonStart < u → (A'.test i).geometry.commonStart < u →
      H.Ready (A.test i).path u → Φ i u

variable {A A'}

theorem ReadsSame.and {Φ Ψ : ι → ℝ → Prop} (h₁ : ReadsSame A A' Φ) (h₂ : ReadsSame A A' Ψ) :
    ReadsSame A A' fun i u => Φ i u ∧ Ψ i u := by
  obtain ⟨H₁, c₁, r₁⟩ := h₁
  obtain ⟨H₂, c₂, r₂⟩ := h₂
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_, fun i u s s' ready =>
    ⟨r₁ i u s s' fun e he => ready e (List.mem_append_left _ he),
      r₂ i u s s' fun e he => ready e (List.mem_append_right _ he)⟩⟩
  rcases List.mem_append.mp he with h | h
  · exact c₁ e h
  · exact c₂ e h

theorem ReadsSame.mono {Φ Ψ : ι → ℝ → Prop} (h : ReadsSame A A' Φ)
    (imp : ∀ i u, (A.test i).geometry.commonStart < u → (A'.test i).geometry.commonStart < u → Φ i u → Ψ i u) :
    ReadsSame A A' Ψ := by
  obtain ⟨H, c, r⟩ := h
  exact ⟨H, c, fun i u s s' ready => imp i u s s' (r i u s s' ready)⟩

theorem ReadsSame.trivial (Φ : ι → ℝ → Prop) (h : ∀ i u, Φ i u) : ReadsSame A A' Φ :=
  ⟨⟨[]⟩, fun _ he => (List.not_mem_nil he).elim, fun i u _ _ _ => h i u⟩

theorem ReadsSame.list {α : Type} (l : List α) {Φ : α → ι → ℝ → Prop} (h : ∀ a ∈ l, ReadsSame A A' (Φ a)) :
    ReadsSame A A' fun i u => ∀ a ∈ l, Φ a i u := by
  induction l with
  | nil => exact ReadsSame.trivial _ fun _ _ a ha => (List.not_mem_nil ha).elim
  | cons a l ih =>
    have head := h a (List.mem_cons.mpr (Or.inl rfl))
    have tail := ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))
    refine (head.and tail).mono fun i u _ _ both x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact both.1
    · exact both.2 x hx

theorem ReadsSame.all {Φ : Fin m → ι → ℝ → Prop} (h : ∀ j, ReadsSame A A' (Φ j)) :
    ReadsSame A A' fun i u => ∀ j, Φ j i u :=
  (ReadsSame.list (List.finRange m) fun j _ => h j).mono fun _ _ _ _ each j => each j (List.mem_finRange j)

theorem ReadsSame.first (e : RateExpression m) (he : RateGapExpression e) (L : ℝ) :
    ReadsSame A A' fun i u => L ≤ e.eval (A.test i).path u :=
  ⟨⟨[(e, L)]⟩, fun d hd => by rw [List.mem_singleton] at hd; subst hd; exact he,
    fun i u _ _ ready => ready _ (List.mem_singleton_self _)⟩

/-- The gaps of the first family after a node. -/
theorem gapsA_reads (p : Fin m) (G : ℝ) :
    ReadsSame A A' fun i u => ∀ j, p < j → G ≤ (A.test i).path.referenceLog p u - (A.test i).path.referenceLog j u := by
  classical
  refine ReadsSame.all fun j => ?_
  by_cases hj : p < j
  · exact (ReadsSame.first (gapComparison p j G).1 (gapComparison_rateGap hj G) G).mono fun i u _ _ x _ => by
      rwa [gapComparison_eval] at x
  · exact ReadsSame.trivial _ fun _ _ h => (hj h).elim

/-- The free logarithms are the same on both families. -/
theorem free_same (same : ∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog) {i : ι} {u : ℝ}
    (s : (A.test i).geometry.commonStart < u) (s' : (A'.test i).geometry.commonStart < u) (l : Fin k) :
    (A'.test i).path.referenceLog (F.freeNode l) u = (A.test i).path.referenceLog (F.freeNode l) u := by
  rw [(A'.test i).path.free_agreement l u (lt_of_le_of_lt (A'.test i).geometry.path_start s'),
    (A.test i).path.free_agreement l u (lt_of_le_of_lt (A.test i).geometry.path_start s), same i]

theorem same_of_free (same : ∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog) {i : ι} {u : ℝ}
    (s : (A.test i).geometry.commonStart < u) (s' : (A'.test i).geometry.commonStart < u) {j : Fin m}
    (hj : j ∈ Set.range F.freeNode) :
    (A'.test i).path.referenceLog j u = (A.test i).path.referenceLog j u := by
  obtain ⟨l, rfl⟩ := hj
  exact free_same same s s' l

/-- The clock is read on the first family. -/
theorem clock_reads (last : Fin m) (isLast : last.val + 1 = m) (L : ℝ) :
    ReadsSame A A' fun _ u => L ≤ Real.exp u :=
  (ReadsSame.first (.logarithm last) (Or.inl ⟨last, rfl⟩) L).mono fun i u s _ h => by
    have node : (A.test i).path.smallestNode = last := Fin.ext (by have := (A.test i).path.smallest_last; omega)
    have here : L ≤ (A.test i).path.referenceLog last u := h
    rwa [← node, (A.test i).path.smallest_log u (lt_of_le_of_lt (A.test i).geometry.path_start s)] at here

/-- The consecutive gaps of the second family from a node on, from those read one by one. -/
theorem tail_reads (s : ℕ) (ih : ∀ (t : Fin m) (h : t.val + 1 < m), s ≤ t.val → ∀ L : ℝ,
      ReadsSame A A' fun i u => L ≤ (A'.test i).path.referenceLog t u - (A'.test i).path.referenceLog ⟨t.val + 1, h⟩ u)
    (G : ℝ) :
    ReadsSame A A' fun i u => ∀ (t : Fin m) (h : t.val + 1 < m), s ≤ t.val →
      G ≤ (A'.test i).path.referenceLog t u - (A'.test i).path.referenceLog ⟨t.val + 1, h⟩ u := by
  classical
  refine ReadsSame.all fun t => ?_
  by_cases hc : t.val + 1 < m ∧ s ≤ t.val
  · exact (ih t hc.1 hc.2 G).mono fun _ _ _ _ x _ _ => x
  · exact ReadsSame.trivial _ fun _ _ h hs => (hc ⟨h, hs⟩).elim

end TwoFamilies

section Step

variable {A : ControlledPacketTests F b R ι} {A' : ControlledPacketTests F b' R' ι}

/-- One consecutive gap of the second family is read at the same time on the first, once the later ones are. -/
theorem step_reads (shape : BlockShape F) (same : ∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog) {M : ℝ}
    (bgA : ∀ i u j, (A.test i).geometry.commonStart < u → |(A.test i).path.referenceBackground u j| ≤ M)
    (bgA' : ∀ i u j, (A'.test i).geometry.commonStart < u → |(A'.test i).path.referenceBackground u j| ≤ M)
    (t : Fin m) (h : t.val + 1 < m)
    (ih : ∀ (t' : Fin m) (h' : t'.val + 1 < m), t.val + 1 ≤ t'.val → ∀ L : ℝ,
      ReadsSame A A' fun i u => L ≤ (A'.test i).path.referenceLog t' u - (A'.test i).path.referenceLog ⟨t'.val + 1, h'⟩ u)
    (L : ℝ) :
    ReadsSame A A' fun i u => L ≤ (A'.test i).path.referenceLog t u - (A'.test i).path.referenceLog ⟨t.val + 1, h⟩ u := by
  classical
  set e : Fin m := ⟨t.val + 1, h⟩ with he_def
  have te : t < e := show t.val < t.val + 1 by omega
  have qstart : ∀ i u, (A'.test i).geometry.commonStart < u → (A'.test i).path.start < u :=
    fun i u s' => lt_of_le_of_lt (A'.test i).geometry.path_start s'
  have pstart : ∀ i u, (A.test i).geometry.commonStart < u → (A.test i).path.start < u :=
    fun i u s => lt_of_le_of_lt (A.test i).geometry.path_start s
  let last : Fin m := ⟨m - 1, by omega⟩
  have isLast : last.val + 1 = m := show m - 1 + 1 = m by omega
  -- the logarithms and the gaps of the second family after the next node
  have logQ : ∀ j : Fin m, t.val + 1 ≤ j.val → ∀ L' : ℝ,
      ReadsSame A A' fun i u => L' ≤ (A'.test i).path.referenceLog j u := by
    intro j hj L'
    refine ((tail_reads _ ih 0).and (clock_reads last isLast L')).mono fun i u _ s' both => ?_
    have := clock_le_of_gaps (A'.test i).path (qstart i u s') j fun t' h' le => both.1 t' h' (by omega)
    linarith [both.2]
  have gapsQ : ∀ j : Fin m, t.val + 1 ≤ j.val → ∀ G : ℝ, ReadsSame A A' fun i u =>
      ∀ j', j < j' → G ≤ (A'.test i).path.referenceLog j u - (A'.test i).path.referenceLog j' u := by
    intro j hj G
    refine (tail_reads _ ih (max G 0)).mono fun i u _ _ tail j' lt => ?_
    exact (le_max_left G 0).trans (gap_of_consecutive (A'.test i).path lt
      (fun t' h' le => (le_max_right G 0).trans (tail t' h' (by omega))) fun h' => tail j h' hj)
  by_cases ht : t ∈ Set.range F.freeNode
  · by_cases he : e ∈ Set.range F.freeNode
    · -- two free nodes: the gap is that of the first family
      refine (ReadsSame.first (gapComparison t e L).1 (gapComparison_rateGap te L) L).mono fun i u s s' x => ?_
      rw [gapComparison_eval] at x
      rw [same_of_free same s s' ht, same_of_free same s s' he]
      exact x
    · -- a free node before a dependent one is a tower over the leading chain
      obtain ⟨l, hl⟩ := ht
      set W := towerWeight F with hW
      set X := max (Real.log (2 * W + 2 * |M| + 1)) (|L| + 1) with hX
      refine ((ReadsSame.all fun j => ReadsSame.first (.logarithm j) (Or.inl ⟨j, rfl⟩) X).and
        (tail_reads _ ih 0)).mono fun i u s s' both => ?_
      obtain ⟨logs, tail⟩ := both
      obtain ⟨A₀, q, B, tuning, rules⟩ := A.free_rules i
      have rule := rules l
      unfold GlobalFreeNodeRule at rule
      rcases rule with ⟨lastNode, _⟩ | ⟨next, adj, _⟩ | ⟨length, chain, terminal, lenpos, chain0, chainLast, links, rest⟩
      · rw [hl] at lastNode
        omega
      · exact (he ⟨next, Fin.ext (by rw [adj, hl])⟩).elim
      · dsimp only at rest
        obtain ⟨x0pos, _, towerRule⟩ := rest
        set x := (A.test i).path.referenceLog (F.freeNode terminal) u with hx
        have xX : X ≤ x := logs (F.freeNode terminal)
        have x1 : |L| + 1 ≤ x := (le_max_right _ _).trans xX
        have xlog : Real.log (2 * W + 2 * |M| + 1) ≤ x := (le_max_left _ _).trans xX
        have W1 : 1 ≤ W := one_le_towerWeight
        -- the chain lies after the next node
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
        -- the chain lies below half the towers of twice the terminal logarithm
        have claim : ∀ (a : ℕ) (ha : a ≤ length),
            (A'.test i).path.referenceLog (chain ⟨length - a, by omega⟩) u ≤ Real.exp^[a] (2 * x) / 2 := by
          intro a
          induction a with
          | zero =>
            intro _
            have : chain ⟨length - 0, by omega⟩ = F.freeNode terminal := by
              rw [← chainLast]
              exact congrArg chain (Fin.ext (show length - 0 = length by omega))
            rw [this, free_same same s s' terminal, ← hx]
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
                0 ≤ (A'.test i).path.referenceLog (chain ⟨length - a, by omega⟩) u -
                  (A'.test i).path.referenceLog j u := fun j lt =>
              gap_of_consecutive (A'.test i).path lt (fun t' h' le => tail t' h' (by omega))
                fun h' => tail _ h' sAfter
            have upper := dependent_le_leading (A'.test i).path (qstart i u s') lead gaps (bgA' i u _ s')
            have big : Real.log (2 * W + 2 * |M| + 1) * 2 ≤ Real.exp^[a] (2 * x) := by
              linarith [le_iterate_exp a (2 * x)]
            have stepBound := tower_step W1 (by linarith) prev
            have weight := mul_le_mul_of_nonneg_right (twice_row_le (F := F) (chain ⟨length - (a + 1), by omega⟩))
              (Real.exp_pos ((A'.test i).path.referenceLog (chain ⟨length - a, by omega⟩) u)).le
            rw [Function.iterate_succ_apply']
            linarith [le_abs_self M]
        -- the tower node lies above the square of the last tower
        have top := claim length le_rfl
        have h0 : chain ⟨length - length, by omega⟩ = e := Fin.ext (by
          have : chain ⟨length - length, by omega⟩ = chain 0 := congrArg chain (Fin.ext (by simp))
          rw [this, chain0, hl])
        rw [h0] at top
        have towerEq := tower_real (A.test i).path (pstart i u s) towerRule
        have iter : Real.exp^[length - 1] (Real.exp x ^ 2) = Real.exp^[length] (2 * x) := by
          obtain ⟨p, hp⟩ : ∃ p, length = p + 1 := ⟨length - 1, by omega⟩
          rw [hp, Nat.add_sub_cancel, Function.iterate_succ_apply, sq, ← Real.exp_add, two_mul]
        rw [← hx, iter] at towerEq
        set Y := Real.exp^[length] (2 * x) with hY
        have Ybig : 2 * x ≤ Y := le_iterate_exp length (2 * x)
        have tail0 : 0 < (Real.log (A₀.scale q (F.freeNode l)) -
            ((Real.exp^[length - 1]) (A₀.scale q (F.freeNode terminal) ^ 2)) ^ 2) *
              Real.exp (u - (A.test i).path.anchor) := mul_pos x0pos (Real.exp_pos _)
        have tEq : (A'.test i).path.referenceLog t u = (A.test i).path.referenceLog t u := by
          rw [← hl]; exact free_same same s s' l
        rw [tEq, ← hl, towerEq]
        nlinarith [le_abs_self L, abs_nonneg L]
  · obtain ⟨σ, tσ, cpos, zero⟩ := F.leading t ht
    have lead : LeadingChild F t σ := ⟨ht, tσ, cpos, zero⟩
    have eσ : e ≤ σ := show t.val + 1 ≤ σ.val from tσ
    rcases eσ.lt_or_eq with eσ | eσ
    · by_cases he : e ∈ Set.range F.freeNode
      · -- a dependent node before free nodes up to its leading child: the caps are small
        have free : ∀ j, e ≤ j → j ≤ σ → j ∈ Set.range F.freeNode := fun j h1 h2 => shape t e σ j ht rfl he lead h1 h2
        obtain ⟨U, capped⟩ := A.cap_control t e σ rfl eσ lead free (F.coefficient t σ / 4) (by linarith)
        have σfree : σ ∈ Set.range F.freeNode := free σ eσ.le le_rfl
        refine (((gapsQ σ (show t.val + 1 ≤ σ.val from eσ.le)
          (Real.log (2 * (rowWeight F t + 1) / F.coefficient t σ))).and (clock_reads last isLast (Real.exp U))).and
          (ReadsSame.first (.logarithm σ) (Or.inl ⟨σ, rfl⟩) (expLevel (F.coefficient t σ / 4) M L))).mono
          fun i u s s' both => ?_
        obtain ⟨⟨gaps, clock⟩, large⟩ := both
        have late : U ≤ u := Real.exp_le_exp.mp clock
        have back : (A.test i).workingAnchor - R.backstep ≤ u := by
          rw [← (A.test i).geometry_backstep]
          exact s.le
        have cap := (capped i u late back).1
        rw [← same_of_free same s s' he, ← same_of_free same s s' σfree] at cap
        have large' : expLevel (F.coefficient t σ / 4) M L ≤ (A'.test i).path.referenceLog σ u := by
          rw [same_of_free same s s' σfree]
          exact large
        exact gap_of_block_end (A'.test i).path (qstart i u s') lead gaps (bgA' i u t s') cap large'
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
          · -- negative: the gap of the first family is negative there
            refine (((gapsA_reads p (Real.log (2 * (∑ j, |rowDifference F t e j| + 1) / -rowDifference F t e p))).and
              (ReadsSame.first (.logarithm p) (Or.inl ⟨p, rfl⟩) (expLevel (-rowDifference F t e p / 2) (2 * M) 1))).and
              (ReadsSame.first (gapComparison t e 0).1 (gapComparison_rateGap te 0) 0)).mono fun i u s _ both => ?_
            obtain ⟨⟨gaps, large⟩, nonneg⟩ := both
            rw [gapComparison_eval] at nonneg
            have neg := gap_of_negative_difference (A.test i).path (pstart i u s) ht he below negative gaps
              (bgA i u t s) (bgA i u e s) large
            exact absurd nonneg (not_le.mpr neg)
          · refine ((gapsQ p pAfter (Real.log (2 * (∑ j, |rowDifference F t e j| + 1) / rowDifference F t e p))).and
              (logQ p pAfter (expLevel (rowDifference F t e p / 2) (2 * M) L))).mono fun i u _ s' both => ?_
            exact gap_of_positive_difference (A'.test i).path (qstart i u s') ht he below positive both.1
              (bgA' i u t s') (bgA' i u e s') both.2
        · have allZero : ∀ j, rowDifference F t e j = 0 := by
            intro j
            by_contra hne
            exact nonempty ⟨j, mem_filter.mpr ⟨mem_univ j, hne⟩⟩
          refine (ReadsSame.first (gapComparison t e (2 * M + 1)).1 (gapComparison_rateGap te _) (2 * M + 1)).mono
            fun i u s _ x => ?_
          rw [gapComparison_eval] at x
          have eq := gap_of_equal_rows (A.test i).path (pstart i u s) ht he allZero (bgA i u t s) (bgA i u e s)
          linarith
    · -- the next node is the leading child
      have leadE : LeadingChild F t e := by rw [eσ]; exact lead
      refine ((gapsQ e (show t.val + 1 ≤ t.val + 1 from le_rfl)
        (Real.log (2 * (rowWeight F t + 1) / F.coefficient t e))).and
        (logQ e (show t.val + 1 ≤ t.val + 1 from le_rfl) (expLevel (F.coefficient t e / 2) M L))).mono
        fun i u _ s' both => ?_
      exact gap_of_next_leading (A'.test i).path (qstart i u s') leadE both.1 (bgA' i u t s') both.2

/-- Every consecutive gap of the second family is read at the same time on the first. -/
theorem consecutive_reads (shape : BlockShape F) (same : ∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog)
    {M : ℝ} (bgA : ∀ i u j, (A.test i).geometry.commonStart < u → |(A.test i).path.referenceBackground u j| ≤ M)
    (bgA' : ∀ i u j, (A'.test i).geometry.commonStart < u → |(A'.test i).path.referenceBackground u j| ≤ M) :
    ∀ (t : Fin m) (h : t.val + 1 < m) (L : ℝ), ReadsSame A A' fun i u =>
      L ≤ (A'.test i).path.referenceLog t u - (A'.test i).path.referenceLog ⟨t.val + 1, h⟩ u := by
  suffices ∀ d (t : Fin m), m - 1 - t.val ≤ d → ∀ (h : t.val + 1 < m) (L : ℝ), ReadsSame A A' fun i u =>
      L ≤ (A'.test i).path.referenceLog t u - (A'.test i).path.referenceLog ⟨t.val + 1, h⟩ u from
    fun t => this _ t le_rfl
  intro d
  induction d with
  | zero =>
    intro t ht h
    exact absurd h (by omega)
  | succ d ih =>
    intro t ht h L
    exact step_reads shape same bgA bgA' t h (fun t' h' le L' => ih t' (by omega) h' L') L

/-- Every common far threshold of rates and gaps is ready on the second family at the times after both common starts
where one more is ready on the first. -/
theorem far_reads (shape : BlockShape F) (same : ∀ i, (A'.test i).path.freeLog = (A.test i).path.freeLog)
    {M : ℝ} (bgA : ∀ i u j, (A.test i).geometry.commonStart < u → |(A.test i).path.referenceBackground u j| ≤ M)
    (bgA' : ∀ i u j, (A'.test i).geometry.commonStart < u → |(A'.test i).path.referenceBackground u j| ≤ M)
    (far : RateThreshold m) (rates : ∀ e ∈ far.comparisons, RateGapExpression e.1) :
    ReadsSame A A' fun i u => far.Ready (A'.test i).path u := by
  have gaps := consecutive_reads shape same bgA bgA'
  have tail := fun G => tail_reads (A := A) (A' := A') 0 (fun t h _ L => gaps t h L) G
  have qstart : ∀ i u, (A'.test i).geometry.commonStart < u → (A'.test i).path.start < u :=
    fun i u s' => lt_of_le_of_lt (A'.test i).geometry.path_start s'
  -- every logarithm of the second family
  have logs : ∀ (j : Fin m) (L : ℝ), ReadsSame A A' fun i u => L ≤ (A'.test i).path.referenceLog j u := by
    intro j L
    have hm : m - 1 < m := by have := j.isLt; omega
    refine ((tail 0).and (clock_reads ⟨m - 1, hm⟩ (show m - 1 + 1 = m by omega) L)).mono fun i u _ s' both => ?_
    have := clock_le_of_gaps (A'.test i).path (qstart i u s') j fun t' h' _ => both.1 t' h' (Nat.zero_le _)
    linarith [both.2]
  -- every gap of the second family
  have gapsAll : ∀ (a c : Fin m), a < c → ∀ L : ℝ,
      ReadsSame A A' fun i u => L ≤ (A'.test i).path.referenceLog a u - (A'.test i).path.referenceLog c u := by
    intro a c lt L
    refine ((tail 0).and (gaps a (by have := c.isLt; have : a.val < c.val := lt; omega) (max L 0))).mono
      fun i u _ _ both => ?_
    exact (le_max_left L 0).trans (gap_of_consecutive (A'.test i).path lt
      (fun t' h' _ => both.1 t' h' (Nat.zero_le _)) fun h' => both.2)
  refine (ReadsSame.list far.comparisons fun d hd => ?_).mono fun i u _ _ each d hd => each d hd
  rcases rates d hd with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨a, c, lt, hj⟩ | ⟨a, c, lt, hj⟩
  · refine (logs j d.2).mono fun i u _ _ x => ?_
    rw [hj]
    exact x
  · refine (logs j (|d.2| * A'.commonBound)).mono fun i u _ s' x => ?_
    rw [hj]
    have started : ((A'.test i).geometry.room true j).start < u := by
      rw [(A'.test i).geometry.common_start]
      exact s'
    have rate := ((A'.test i).geometry.real_rate_bounds true j j u started).1
    have C := (A'.test i).geometry.constant_positive
    have bound := A'.geometry_bound i
    have scaled : |d.2| ≤ (A'.test i).path.referenceLog j u / (A'.test i).geometry.constant := by
      rw [le_div_iff₀ C]
      exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans x
    exact (le_abs_self _).trans (scaled.trans rate)
  · refine (gapsAll a c lt d.2).mono fun i u _ _ x => ?_
    rw [hj]
    simp only [RateExpression.eval]
    linarith
  · refine (gapsAll a c lt (|d.2| * A'.commonBound)).mono fun i u _ s' x => ?_
    rw [hj]
    simp only [RateExpression.eval]
    have started : ((A'.test i).geometry.room true a).start < u := by
      rw [(A'.test i).geometry.common_start]
      exact s'
    have rate := ((A'.test i).geometry.real_gap_bounds true a a c u started lt).1
    have C := (A'.test i).geometry.constant_positive
    have bound := A'.geometry_bound i
    have scaled : |d.2| ≤ ((A'.test i).path.referenceLog a u - (A'.test i).path.referenceLog c u) /
        (A'.test i).geometry.constant := by
      rw [le_div_iff₀ C]
      exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans x
    linarith [le_abs_self d.2, scaled.trans rate]

end Step

#print axioms clock_le_of_gaps
#print axioms gap_of_consecutive
#print axioms dependent_le_leading
#print axioms tower_step
#print axioms step_reads
#print axioms consecutive_reads
#print axioms far_reads

end Hilbert16.CleanRoom.LeftSlack
