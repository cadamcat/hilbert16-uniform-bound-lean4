import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarFilter
import Hilbert16.CleanRoom.Calculus.FarPaths
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagSequences.BackgroundTail
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.SuffixAffine
import Hilbert16.LocalElimination.Source.ParentChamberFreeBoundary
import Hilbert16.LocalElimination.Source.ParentChamberPathScales
import Hilbert16.LocalElimination.Source.ParentChamberScales
import Hilbert16.LocalElimination.Source.ParentChamberTower
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineMarginRoom
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
import Hilbert16.Separation.Flags
import Hilbert16.Separation.HeightRegimes
/-! # Parent chambers reached far along the paths of controlled families

The chart scales at the far points of a controlled family, read along its far filter (`farFilter`), are ordered as the
scales of the flag: the free scales are the scales of the paths of the members, which diverge with their gaps along the
far filter, and the two comparisons at free nodes hold uniformly in the members.

* At a free node followed by a dependent node every member continues by the tower rule. Its chain of leading children
  is the one chain of leading children of the flag from that node (`leadingChain_unique`), so the tower is read on the
  same chart scales for every member (`dependent_successor_ratio_of_family_rules`).
* At a free node before the leading child `p` of an earlier dependent node, the last dependent node `d` before the free
  node has its leading child `c` at or after `p` (`leadingChild_le_of_le`), and the nodes after `d` up to `c` are free;
  so the common cap control of the family bounds the logarithm of the free node by the logarithm and the scale of `c`,
  hence of `p`, past one common time (`farScale_cap`).

So finitely many strict affine margins of the chart on one closed ordinary ball, which hold along the reference
sequence, hold along the far filter (`chamber_along`), hence at every far point of one level. A chamber containing every
free input which satisfies its margins over the ball is therefore reached far along the paths as soon as the free room
of the chart is (`FarPathFree.of_chamber`); with the positive orthant in the free room of the chart, a core containing
the chamber has far free inputs (`farPathFree_of_chamber`).
Source: `02-flags.tex:197–259,288–337`; `03-separation.tex:78–112`; `04-calculus.tex:46–72`;
`07-regular.tex:593–603`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences Hilbert16.RawPackets
open Hilbert16.CleanRoom Filter Set
open scoped Topology

/-! ### Chains of leading children -/

section Chains

variable {m k : ℕ} {F : FlagSignature m k}

/-- Two chains of leading children from one node, each ending at its first free node, have the same length and the same
terminal free node. -/
theorem leadingChain_unique {len len' : ℕ} {chain : Fin (len + 1) → Fin m} {chain' : Fin (len' + 1) → Fin m}
    (start : chain 0 = chain' 0)
    (links : ∀ a : Fin len, LeadingChild F (chain a.castSucc) (chain a.succ))
    (links' : ∀ a : Fin len', LeadingChild F (chain' a.castSucc) (chain' a.succ))
    {t t' : Fin k} (last : chain (Fin.last len) = F.freeNode t) (last' : chain' (Fin.last len') = F.freeNode t') :
    len = len' ∧ t = t' := by
  have agree : ∀ a (ha : a ≤ len) (ha' : a ≤ len'),
      chain ⟨a, Nat.lt_succ_of_le ha⟩ = chain' ⟨a, Nat.lt_succ_of_le ha'⟩ := by
    intro a
    induction a with
    | zero =>
      intro _ _
      exact (congrArg chain (Fin.ext (by simp))).trans (start.trans (congrArg chain' (Fin.ext (by simp))))
    | succ a ih =>
      intro ha ha'
      have h₁ : LeadingChild F (chain ⟨a, by omega⟩) (chain ⟨a + 1, by omega⟩) := links ⟨a, by omega⟩
      have h₂ : LeadingChild F (chain' ⟨a, by omega⟩) (chain' ⟨a + 1, by omega⟩) := links' ⟨a, by omega⟩
      rw [ih (by omega) (by omega)] at h₁
      exact Hilbert16.FlagPaths.leadingChild_unique h₁ h₂
  rcases lt_trichotomy len len' with lt | eq | lt
  · exact ((links' ⟨len, lt⟩).1
      ⟨t, last.symm.trans ((agree len le_rfl lt.le).trans (congrArg chain' (Fin.ext rfl)))⟩).elim
  · subst eq
    exact ⟨rfl, F.freeNode.injective (last.symm.trans ((agree len le_rfl le_rfl).trans last'))⟩
  · exact ((links ⟨len', lt⟩).1
      ⟨t', last'.symm.trans ((agree len' lt.le le_rfl).symm.trans (congrArg chain (Fin.ext rfl)))⟩).elim

/-- A dependent node at or after another one has its leading child at or after the leading child of the other: a
leading child before would make the later scale exponentially larger than the earlier one along the flag.
Source: `02-flags.tex:17–49,232–247`. -/
theorem leadingChild_le_of_le (A : FlagSequence F) {i d p c : Fin m} (order : i ≤ d)
    (hi : LeadingChild F i p) (hd : LeadingChild F d c) : p ≤ c := by
  rcases order.eq_or_lt with rfl | lt
  · exact (Hilbert16.FlagPaths.leadingChild_unique hi hd).le
  by_contra hcp
  have cp : c < p := lt_of_not_ge hcp
  have limd := original_dependent_log_limit A d hd.1 c hd.2.2.2
  have prod := (original_dependent_log_limit A i hi.1 p hi.2.2.2).mul (A.hierarchy c p cp)
  rw [mul_zero] at prod
  have below : ∀ᶠ q in atTop, Real.log (A.scale q d) / A.scale q c ≤
      Real.log (A.scale q i) / A.scale q p * (A.scale q p / A.scale q c) := by
    filter_upwards [(A.hierarchy i d lt).eventually (gt_mem_nhds zero_lt_one)] with q hq
    have le : A.scale q d ≤ A.scale q i := by
      have := (div_lt_iff₀ (A.positive q i)).mp hq
      linarith
    rw [div_mul_div_comm, mul_comm (Real.log (A.scale q i)), mul_div_mul_left _ _ (A.positive q p).ne']
    exact (div_le_div_iff_of_pos_right (A.positive q c)).mpr (Real.log_le_log (A.positive q d) le)
  exact absurd (le_of_tendsto_of_tendsto limd prod below) (not_le.mpr hd.2.2.1)

end Chains

/-! ### The tower at a free node of varying paths -/

private theorem freeLog_eq_real {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (l : Fin k) {u : ℝ}
    (after : P.start < u) : P.freeLog u l = (P.referenceLog (F.freeNode l) u : ℂ) := by
  apply Complex.ext
  · exact (P.free_agreement l u after).symm
  · simpa only [Complex.ofReal_im] using P.freeLog_real u after l

/-- The explicit free boundary tower dominates the adjacent dependent scale recomputed with new ordinary backgrounds,
along a filter of points each read on its own path following the free rules: the chain of leading children of the tower
is the one chain of the flag from the dependent node, so its length and its terminal free node do not depend on the
path. Source: `02-flags.tex:321–337`. -/
theorem dependent_successor_ratio_of_family_rules {X : Type} {m k : ℕ} {F : FlagSignature m k}
    (path : X → FreePath F) (rules : ∀ t, FollowsFreeRules (path t)) (l : Fin k) (d : Fin m)
    (adjacent : d.val = (F.freeNode l).val + 1) (dependent : d ∉ range F.freeNode)
    {L : Filter X} (clock : X → ℝ) (scale : Fin m → X → ℝ) (positive : ∀ i t, 0 < scale i t)
    (free : ∀ j : Fin k, ∀ᶠ t in L,
      scale (F.freeNode j) t = Real.exp ((path t).referenceLog (F.freeNode j) (clock t)))
    (start : ∀ᶠ t in L, (path t).start < clock t)
    (diverges : ∀ j, d ≤ j → Tendsto (scale j) L atTop)
    (leading : ∀ {i j}, d ≤ i → LeadingChild F i j →
      Tendsto (fun t => Real.log (scale i t) / scale j t) L (𝓝 (F.coefficient i j))) :
    Tendsto (fun t => scale d t / scale (F.freeNode l) t) L (𝓝 0) := by
  by_cases chains : ∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k), 0 < length ∧
      (chain 0).val = (F.freeNode l).val + 1 ∧ chain (Fin.last length) = F.freeNode terminal ∧
      ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)
  · obtain ⟨length, chain, terminal, lengthPos, first, last, links⟩ := chains
    have begin : chain 0 = d := Fin.ext (first.trans adjacent.symm)
    have mono : StrictMono chain :=
      Fin.strictMono_iff_lt_succ.mpr fun j => (links j).2.1
    have after (j : Fin (length + 1)) : d ≤ chain j := by
      rw [← begin]
      exact mono.monotone (Fin.zero_le j)
    let W (t : X) := (Real.exp^[length - 1]) (scale (F.freeNode terminal) t ^ 2)
    have small : Tendsto (fun t => scale d t / Real.exp (W t)) L (𝓝 0) := by
      have h := leading_chain_tower_ratio length (fun j => scale (chain j))
        (fun j => positive (chain j)) (fun j => diverges (chain j) (after j))
        (fun j => ⟨_, leading (after j.castSucc) (links j)⟩)
      have count : length = (length - 1) + 1 := by omega
      exact h.congr fun t => by
        rw [begin, last]
        change scale d t / (Real.exp^[length]) (scale (F.freeNode terminal) t ^ 2) =
          scale d t / Real.exp ((Real.exp^[length - 1]) (scale (F.freeNode terminal) t ^ 2))
        congr 1
        calc
          (Real.exp^[length]) (scale (F.freeNode terminal) t ^ 2) =
              (Real.exp^[(length - 1) + 1]) (scale (F.freeNode terminal) t ^ 2) :=
            congrArg (fun n => (Real.exp^[n]) (scale (F.freeNode terminal) t ^ 2)) count
          _ = _ := Function.iterate_succ_apply' _ _ _
    have terminalDiv := diverges (F.freeNode terminal) (last ▸ after (Fin.last length))
    have square : Tendsto (fun t => scale (F.freeNode terminal) t ^ 2) L atTop := by
      apply tendsto_atTop_mono' L ?_ terminalDiv
      filter_upwards [terminalDiv.eventually_ge_atTop 1] with t ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (positive (F.freeNode terminal) t).le]
    have wDiv : Tendsto W L atTop :=
      Hilbert16.Separation.tendsto_exp_iterate_atTop square (length - 1)
    refine squeeze_zero' (Eventually.of_forall fun t =>
      div_nonneg (positive d t).le (positive (F.freeNode l) t).le) ?_ small
    filter_upwards [free l, free terminal, start, wDiv.eventually_ge_atTop 1] with t hl hterminal ht hw
    obtain ⟨Anchor, q, B, tuning, allRules⟩ := rules t
    rcases allRules l with ⟨lastNode, _⟩ | ⟨next, nextIndex, _⟩ |
      ⟨length', chain', terminal', _, first', last', links', xPos, _, formula⟩
    · have := d.isLt
      omega
    · exact (dependent ⟨next, Fin.ext (nextIndex.trans adjacent.symm)⟩).elim
    · obtain ⟨hlength, hterminal'⟩ :=
        leadingChain_unique (Fin.ext (first.trans first'.symm)) links links' last last'
      subst hlength
      subst hterminal'
      let x := Real.log (Anchor.scale q (F.freeNode l)) -
        ((Real.exp^[length - 1]) (Anchor.scale q (F.freeNode terminal) ^ 2)) ^ 2
      have logFormula : (path t).referenceLog (F.freeNode l) (clock t) =
          W t ^ 2 + x * Real.exp (clock t - (path t).anchor) := by
        apply Complex.ofReal_injective
        rw [← freeLog_eq_real (path t) l ht, formula, freeLog_eq_real (path t) terminal ht,
          ← Complex.ofReal_exp, ← Complex.ofReal_pow, Hilbert16.FlagPaths.complex_exp_iterate_ofReal]
        rw [← hterminal]
        dsimp only [W, x]
        push_cast
        rfl
      have below : Real.exp (W t) ≤ scale (F.freeNode l) t := by
        rw [hl, logFormula]
        have hW : W t ≤ W t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (by linarith : 0 ≤ W t)]
        have hx : 0 < x := xPos
        exact Real.exp_le_exp.mpr (hW.trans (le_add_of_nonneg_right
          (mul_nonneg hx.le (Real.exp_pos _).le)))
      exact div_le_div_of_nonneg_left (positive d t).le (Real.exp_pos _) below
  · have none : ∀ᶠ t in L, False := start.mono fun t _ => by
      obtain ⟨Anchor, q, B, tuning, allRules⟩ := rules t
      rcases allRules l with ⟨lastNode, _⟩ | ⟨next, nextIndex, _⟩ |
        ⟨length', chain', terminal', lengthPos', first', last', links', _⟩
      · have := d.isLt
        omega
      · exact dependent ⟨next, Fin.ext (nextIndex.trans adjacent.symm)⟩
      · exact chains ⟨length', chain', terminal', lengthPos', first', last', links'⟩
    rw [eventually_false_iff_eq_bot] at none
    rw [none]
    exact tendsto_bot

/-! ### The chart scales along the far filter -/

section FarScales

open Classical

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
  (C : RealFlagCoordinates F n b) (A : ControlledPacketTests F b R ι) (far₀ : RateThreshold m) (O : Set (Space n))

/-- The real free input of a member at a time. -/
def farInput (x : ι × ℝ × Space n) : Space k := fun j => Real.exp ((A.test x.1).path.freeLog x.2.1 j).re

/-- The ordinary part of the chart point read along the far filter: the ordinary point at the far points of level zero,
the ordinary part of the first reference elsewhere. -/
def farOrdinaryPart (x : ι × ℝ × Space n) : Space n :=
  if x ∈ farSets A far₀ O 0 then x.2.2 else fun j => C.reference 0 (Fin.castAdd k j)

/-- The free part of the chart point read along the far filter: the free input of the member at the time at the far
points of level zero, the free part of the first reference elsewhere. -/
def farFreePart (x : ι × ℝ × Space n) : Space k :=
  if x ∈ farSets A far₀ O 0 then farInput A x else fun j => C.reference 0 (Fin.natAdd n j)

/-- The chart scales at the chart point read along the far filter. -/
def farScale (i : Fin m) (x : ι × ℝ × Space n) : ℝ :=
  C.scale (Fin.append (farOrdinaryPart C A far₀ O x) (farFreePart C A far₀ O x)) i

variable {C A far₀ O}

/-- Past its start, the free input of a member is real. -/
theorem farInput_actual {x : ι × ℝ × Space n} (start : (A.test x.1).path.start < x.2.1) :
    (fun j : Fin k => (Complex.exp ((A.test x.1).path.freeLog x.2.1 j)).re) = farInput A x := by
  funext j
  rw [Complex.exp_re, (A.test x.1).path.freeLog_real x.2.1 start j, Real.cos_zero, mul_one]
  rfl

theorem farOrdinaryPart_of_mem {x : ι × ℝ × Space n} (hx : x ∈ farSets A far₀ O 0) :
    farOrdinaryPart C A far₀ O x = x.2.2 := by
  simp only [farOrdinaryPart, hx, ite_true]

theorem farFreePart_of_mem {x : ι × ℝ × Space n} (hx : x ∈ farSets A far₀ O 0) :
    farFreePart C A far₀ O x = farInput A x := by
  simp only [farFreePart, hx, ite_true]

theorem farOrdinaryPart_mem (contained : O ⊆ C.ordinaryDomain) (x : ι × ℝ × Space n) :
    farOrdinaryPart C A far₀ O x ∈ C.ordinaryDomain := by
  unfold farOrdinaryPart
  split_ifs with hx
  · exact contained hx.1
  · exact C.reference_ordinary 0

variable (inside : ∀ (i : ι) (u : ℝ), (A.test i).workingAnchor - R.backstep < u → far₀.Ready (A.test i).path u →
  (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) ∈ C.freeDomain)

include inside in
theorem farFreePart_mem (x : ι × ℝ × Space n) : farFreePart C A far₀ O x ∈ C.freeDomain := by
  unfold farFreePart
  split_ifs with hx
  · rw [← farInput_actual ((A.test x.1).path_backstep.trans_lt hx.2.1)]
    exact inside x.1 x.2.1 hx.2.1 hx.2.2.1
  · exact C.reference_free 0

variable (contained : O ⊆ C.ordinaryDomain)

include inside contained in
theorem farScale_pos (i : Fin m) (x : ι × ℝ × Space n) : 0 < farScale C A far₀ O i x :=
  C.positive _ (farOrdinaryPart_mem contained x) _ (farFreePart_mem inside x) i

include inside contained in
/-- Along the far filter the free chart scales are the scales of the paths of the members. -/
theorem farScale_free (j : Fin k) : ∀ᶠ x in farFilter A far₀ O,
    farScale C A far₀ O (F.freeNode j) x = Real.exp ((A.test x.1).path.referenceLog (F.freeNode j) x.2.1) :=
  (farFilter_mem_sets A far₀ O 0).mono fun x hx => by
    have start := (A.test x.1).path_backstep.trans_lt hx.2.1
    calc farScale C A far₀ O (F.freeNode j) x = farFreePart C A far₀ O x j :=
          C.free_identity _ (farOrdinaryPart_mem contained x) _ (farFreePart_mem inside x) j
      _ = farInput A x j := by rw [farFreePart_of_mem hx]
      _ = Real.exp ((A.test x.1).path.referenceLog (F.freeNode j) x.2.1) :=
          (congrArg Real.exp ((A.test x.1).path.free_agreement j x.2.1 start)).symm

include inside contained in
theorem farScale_free_diverges (j : Fin k) :
    Tendsto (farScale C A far₀ O (F.freeNode j)) (farFilter A far₀ O) atTop :=
  (Real.tendsto_exp_atTop.comp (farFilter_log A far₀ O (F.freeNode j))).congr'
    ((farScale_free inside contained j).mono fun _ h => h.symm)

/-- At the far points of level zero the logarithms of the path of the member decrease along the nodes. -/
theorem farSets_log_anti {x : ι × ℝ × Space n} (hx : x ∈ farSets A far₀ O 0) {a a' : Fin m} (le : a ≤ a') :
    (A.test x.1).path.referenceLog a' x.2.1 ≤ (A.test x.1).path.referenceLog a x.2.1 := by
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  · have := farList_gap hx.2.2.2 lt
    linarith

include inside contained in
/-- Before the leading child of a dependent node, the logarithm of a free scale is negligible relative to the scale of
that child along the far filter: the last dependent node before the free node has its leading child at or after that
child, with free nodes in between, and the common cap control of the family bounds the logarithm of the free node by
the logarithm and the scale of its leading child past one common time.
Source: `02-flags.tex:305–322,470–493`; `04-calculus.tex:50–54`. -/
theorem farScale_cap {i j p : Fin m} (ij : i < j) (hj : j ∈ range F.freeNode) (jp : j < p)
    (child : LeadingChild F i p) :
    Tendsto (fun x => Real.log (farScale C A far₀ O j x) / farScale C A far₀ O p x) (farFilter A far₀ O) (𝓝 0) := by
  obtain ⟨a, rfl⟩ := hj
  have hp : p ∈ range F.freeNode :=
    leadingChild_free_interval C.flag C.flag_saturated child.1 ⟨a, rfl⟩ child.2.2.2 ij jp.le le_rfl
  obtain ⟨p₀, rfl⟩ := hp
  let D := Finset.univ.filter fun x : Fin m => x < (F.freeNode a) ∧ x ∉ range F.freeNode
  have iD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij, child.1⟩
  let d := D.max' ⟨i, iD⟩
  have dD := (Finset.mem_filter.mp (D.max'_mem ⟨i, iD⟩)).2
  have id : i ≤ d := D.le_max' i iD
  have maximal (x : Fin m) (dx : d < x) (xj : x < (F.freeNode a)) : x ∈ range F.freeNode := by
    by_contra hx
    exact absurd (D.le_max' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, xj, hx⟩)) (not_le.mpr dx)
  obtain ⟨c, dc, lead, before⟩ := F.leading d dD.2
  have hc : LeadingChild F d c := ⟨dD.2, dc, lead, before⟩
  have pc : (F.freeNode p₀) ≤ c := leadingChild_le_of_le C.flag id child hc
  let e : Fin m := ⟨d.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt dD.1) (F.freeNode a).isLt⟩
  have ej : e ≤ (F.freeNode a) := Nat.succ_le_of_lt dD.1
  have ec : e < c := lt_of_le_of_lt ej (lt_of_lt_of_le jp pc)
  have interval (x : Fin m) (ex : e ≤ x) (xc : x ≤ c) : x ∈ range F.freeNode := by
    rcases lt_or_ge x (F.freeNode a) with xj | jx
    · exact maximal x (Nat.lt_of_succ_le ex) xj
    · exact leadingChild_free_interval C.flag C.flag_saturated dD.2 ⟨a, rfl⟩ before dD.1 jx xc
  have cap := A.cap_control d e c rfl ec hc interval
  have logSmall := divergent_log_div_self (farScale_free_diverges inside contained p₀)
  rw [tendsto_order]
  refine ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [farScale_free inside contained a, farScale_free inside contained p₀,
      farFilter_mem_sets A far₀ O 0] with x hjx hpx hmem
    rw [hjx, hpx, Real.log_exp]
    exact ha'.trans_le (div_nonneg (farList_log hmem.2.2.2 _) (Real.exp_pos _).le)
  · obtain ⟨U, hU⟩ := cap (a' / 2) (half_pos ha')
    filter_upwards [farScale_free inside contained a, farScale_free inside contained p₀,
      farFilter_mem_sets A far₀ O 0, (farFilter_time A far₀ O).eventually_ge_atTop U,
      logSmall.eventually (gt_mem_nhds (half_pos ha'))] with x hjx hpx hmem hu hsmall
    have capx := (hU x.1 x.2.1 hu hmem.2.1.le).1
    have je := farSets_log_anti hmem ej
    have cp := farSets_log_anti hmem pc
    rw [hpx, Real.log_exp] at hsmall
    rw [hjx, hpx, Real.log_exp]
    have expLe := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cp) (half_pos ha').le
    have bound : (A.test x.1).path.referenceLog (F.freeNode a) x.2.1 ≤
        (A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1 +
          a' / 2 * Real.exp ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1) := by
      linarith
    have expPos := Real.exp_pos ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1)
    calc (A.test x.1).path.referenceLog (F.freeNode a) x.2.1 /
          Real.exp ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1)
        ≤ ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1 +
            a' / 2 * Real.exp ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1)) /
          Real.exp ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1) :=
          (div_le_div_iff_of_pos_right expPos).mpr bound
      _ = (A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1 /
            Real.exp ((A.test x.1).path.referenceLog (F.freeNode p₀) x.2.1) + a' / 2 := by
          rw [add_div, mul_div_assoc, div_self expPos.ne', mul_one]
      _ < a' := by linarith

include inside contained in
/-- The chart scales along the far filter are ordered as the scales of the flag.
Source: `02-flags.tex:197–259,288–337`. -/
theorem farScale_ordered : ∀ i, Tendsto (farScale C A far₀ O i) (farFilter A far₀ O) atTop ∧
    ∀ j, i < j → Tendsto (fun x => farScale C A far₀ O j x / farScale C A far₀ O i x) (farFilter A far₀ O) (𝓝 0) := by
  have positive := farScale_pos inside contained
  have freeDiverges : ∀ i ∈ range F.freeNode, Tendsto (farScale C A far₀ O i) (farFilter A far₀ O) atTop := by
    rintro _ ⟨j, rfl⟩
    exact farScale_free_diverges inside contained j
  have dependency : ∀ i ∉ range F.freeNode, ∀ᶠ x in farFilter A far₀ O,
      Real.log (farScale C A far₀ O i x) = (∑ j, F.coefficient i j * farScale C A far₀ O j x) +
        C.background (farOrdinaryPart C A far₀ O x) i :=
    fun i hi => Eventually.of_forall fun x =>
      C.dependency _ (farOrdinaryPart_mem contained x) _ (farFreePart_mem inside x) i hi
  have bounded : ∀ i, ∃ B : ℝ, ∀ᶠ x in farFilter A far₀ O, |C.background (farOrdinaryPart C A far₀ O x) i| ≤ B :=
    fun i => ⟨C.backgroundBound, Eventually.of_forall fun x =>
      (norm_le_pi_norm (C.background _) i).trans (C.background_bounded _ (farOrdinaryPart_mem contained x))⟩
  refine orderedScales_of_freeComparisons C.flag (farScale C A far₀ O)
    (fun i x => C.background (farOrdinaryPart C A far₀ O x) i) positive freeDiverges dependency bounded ?_ ?_
  · intro i d hi next suffix
    obtain ⟨l, rfl⟩ := hi
    have after : F.freeNode l < d := show (F.freeNode l).val < d.val by omega
    by_cases hd : d ∈ range F.freeNode
    · obtain ⟨p, rfl⟩ := hd
      apply ratio_zero_of_log_gap _ _ (positive _) (positive _)
      refine (farFilter_gap A far₀ O after).congr' ?_
      filter_upwards [farScale_free inside contained l, farScale_free inside contained p] with x hl hp
      rw [hl, hp, Real.log_exp, Real.log_exp]
    · apply dependent_successor_ratio_of_family_rules (fun x => (A.test x.1).path) (fun x => A.free_rules x.1)
        l d next hd (fun x => x.2.1) (farScale C A far₀ O) positive (farScale_free inside contained)
        (farFilter_start A far₀ O)
      · exact fun h dh => (suffix h (after.trans_le dh)).1
      · intro h p dh child
        have ordered := suffix p (after.trans_le (dh.trans child.2.1.le))
        exact leading_limit_of_ordered_suffix (farScale C A far₀ O)
          (fun i x => C.background (farOrdinaryPart C A far₀ O x) i) child (positive p) ordered.1
          ordered.2 (dependency h child.1) (bounded h)
  · intro i j p ij hj jp child
    exact farScale_cap inside contained ij hj jp child

end FarScales

/-! ### Margins along a filter -/

/-- Strict affine margins of a chart which hold along its reference sequence, on a compact ordinary set, hold along
every filter of chart points whose scales are ordered and whose ordinary parts lie eventually in that set.
Source: `02-flags.tex:197–259`; `03-separation.tex:78–112`. -/
theorem chamber_along {X : Type} {L : Filter X} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) {O : Set (Space n)}
    (compact : IsCompact O) (contained : O ⊆ C.ordinaryDomain)
    (f : Space (n + k) → ℝ) (lower : ℝ) (affine : FlagAffine C f)
    (anchorMargin : ∀ᶠ q in atTop, lower < f (C.reference q))
    (closedMargin : ∀ᶠ q in atTop, ∀ t ∈ O, lower < f (realFlagFixedFreePoint C q t))
    {ord : X → Space n} {fr : X → Space k} (ordIn : ∀ x, ord x ∈ C.ordinaryDomain)
    (frIn : ∀ x, fr x ∈ C.freeDomain) (inO : ∀ᶠ x in L, ord x ∈ O)
    (S : Hilbert16.Separation.OrderedScaleFamily L m)
    (actual : ∀ x i, S.value i x = C.scale (Fin.append (ord x) (fr x)) i) :
    ∀ᶠ x in L, lower < f (Fin.append (ord x) (fr x)) := by
  classical
  obtain ⟨c, r, _, hr, identify⟩ := affine
  have formula (x : X) : f (Fin.append (ord x) (fr x)) = (∑ i, c i * S.value i x) + r (ord x) := by
    rw [identify _ ⟨by simpa only [Fin.append_left] using ordIn x, by simpa only [Fin.append_right] using frIn x⟩]
    simp only [Fin.append_left, actual x]
  by_cases hzero : ∀ i, c i = 0
  · obtain ⟨q, hq⟩ := closedMargin.exists
    have margin (t : Space n) (ht : t ∈ O) : lower < r t := by
      have h := hq t ht
      rw [identify _ (realFlagFixedFreePoint_mem C q t (contained ht))] at h
      simpa only [realFlagFixedFreePoint, Fin.append_left, hzero, zero_mul,
        Finset.sum_const_zero, zero_add] using h
    filter_upwards [inO] with x hx
    simpa only [formula x, hzero, zero_mul, Finset.sum_const_zero, zero_add] using margin _ hx
  · let support := Finset.univ.filter (fun i => c i ≠ 0)
    have nonempty : support.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp hzero
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let first := support.min' nonempty
    have nonzero : c first ≠ 0 := (Finset.mem_filter.mp (support.min'_mem nonempty)).2
    have before (i : Fin m) (hi : i < first) : c i = 0 := by
      by_contra notzero
      exact (not_le_of_gt hi) (support.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, notzero⟩))
    let ordinary (q : ℕ) : Space n := fun j => C.reference q (Fin.castAdd k j)
    have converges : Tendsto (fun q => r (ordinary q)) atTop (𝓝 (r b)) :=
      ((hr b C.ordinary_contains).continuousAt.tendsto).comp C.ordinary_limit
    have reference (q : ℕ) :
        f (C.reference q) = (∑ i, c i * C.flag.scale q i) + r (ordinary q) := by
      simpa only [C.reference_scale q, ordinary] using
        identify (C.reference q) ⟨C.reference_ordinary q, C.reference_free q⟩
    have original := suffix_affine_limit (fun i q => C.flag.scale q i) first
      (fun q => C.flag.positive q first) (C.flag.diverges first) (C.flag.hierarchy first)
      c before (fun q => r (ordinary q)) (eventually_abs_bound converges)
    have lowerRatio : Tendsto (fun q => lower / C.flag.scale q first) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (C.flag.diverges first)
    have lead : 0 < c first := by
      apply lt_of_le_of_ne _ nonzero.symm
      apply le_of_tendsto_of_tendsto lowerRatio original
      filter_upwards [anchorMargin] with q hq
      rw [reference] at hq
      exact (div_le_div_iff_of_pos_right (C.flag.positive q first)).mpr hq.le
    obtain ⟨M, bound⟩ :=
      (compact.image_of_continuousOn ((hr.continuousOn.mono contained).abs)).bddAbove
    have bounded : ∃ B : ℝ, ∀ᶠ x in L, |r (ord x)| ≤ B :=
      ⟨M, inO.mono fun x hx => bound (mem_image_of_mem _ hx)⟩
    have normalized := suffix_affine_limit S.value first (S.positive first) (S.divergent first)
      (S.separated first) c before (fun x => r (ord x)) bounded
    have diverges := divergent_of_positive_ratio (S.divergent first) lead normalized
    exact (diverges.eventually (eventually_gt_atTop lower)).mono fun x hx => by
      rw [formula x]
      exact hx

/-! ### Chambers -/

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A chart whose free room is reached far along the paths keeps finitely many strict affine margins on one closed
ordinary ball far along the paths: a chamber containing every free input of the chart which satisfies the margins over
the ball is reached far along the paths. The refinement is that of the free room of the chart; the far threshold of a
family joins the threshold of the free room with the logarithms and logarithm gaps at one level.
Source: `02-flags.tex:197–259,288–336`; `03-separation.tex:78–112`; `04-calculus.tex:46–72`. -/
theorem FarPathFree.of_chamber {I : Type} [Fintype I] {V : Set (Space k)}
    (C : RealFlagCoordinates F n b) {r : ℝ} (radius : 0 < r)
    (ordinary : Metric.closedBall b r ⊆ C.ordinaryDomain)
    (prior : FarPathFree F b C.freeDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) (affine : ∀ i, FlagAffine C (f i))
    (seed : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (realFlagFixedFreePoint C q t))
    (room : ∀ v ∈ C.freeDomain, (∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (Fin.append t v)) → v ∈ V) :
    FarPathFree F b V := by
  intro R
  obtain ⟨R', refines, families⟩ := prior R
  refine ⟨R', refines, fun R'' ι A w => ?_⟩
  obtain ⟨far₀, common₀, inside₀⟩ := families R'' ι A w
  have ordered := farScale_ordered (O := Metric.closedBall b r) inside₀ ordinary
  let S : Hilbert16.Separation.OrderedScaleFamily (farFilter A far₀ (Metric.closedBall b r)) m :=
    ⟨farScale C A far₀ (Metric.closedBall b r), farScale_pos inside₀ ordinary, fun i => (ordered i).1,
      fun i j ij => (ordered i).2 j ij⟩
  have margins : ∀ᶠ x in farFilter A far₀ (Metric.closedBall b r), ∀ i, lower i < f i
      (Fin.append (farOrdinaryPart C A far₀ (Metric.closedBall b r) x) (farFreePart C A far₀ (Metric.closedBall b r) x)) := by
    refine eventually_all.mpr fun i => ?_
    have anchors : ∀ᶠ q in atTop, lower i < f i (C.reference q) := by
      filter_upwards [seed, C.ordinary_limit.eventually (Metric.closedBall_mem_nhds b radius)]
        with q hq ht
      simpa only [realFlagFixedFreePoint_reference] using hq _ ht i
    exact chamber_along C (isCompact_closedBall b r) ordinary (f i) (lower i) (affine i) anchors
      (seed.mono fun q hq t ht => hq t ht i) (farOrdinaryPart_mem ordinary) (farFreePart_mem inside₀)
      ((farFilter_mem_sets A far₀ _ 0).mono fun x hx => by rw [farOrdinaryPart_of_mem hx]; exact hx.1) S
      (fun _ _ => rfl)
  obtain ⟨T, hT⟩ := eventually_farFilter A far₀ _ margins
  refine ⟨⟨far₀.comparisons ++ (farList m (max T 0)).comparisons⟩, common₀.append (commonFar_farList A _),
    fun i u past ready => ?_⟩
  obtain ⟨ready₀, readyT⟩ := (RateThreshold.ready_append _ _).mp ready
  have start : (A.test i).path.start < u := (A.test i).path_backstep.trans_lt past
  refine room _ (inside₀ i u past ready₀) fun t ht i' => ?_
  have memT : (i, u, t) ∈ farSets A far₀ (Metric.closedBall b r) T :=
    ⟨ht, past, ready₀, farList_mono (le_max_left _ _) readyT⟩
  have mem0 : (i, u, t) ∈ farSets A far₀ (Metric.closedBall b r) 0 :=
    ⟨ht, past, ready₀, farList_mono (le_max_right _ _) readyT⟩
  have h := hT _ memT i'
  rw [farOrdinaryPart_of_mem mem0, farFreePart_of_mem mem0] at h
  have actual : (fun j : Fin k => (Complex.exp ((A.test i).path.freeLog u j)).re) = farInput A (i, u, t) :=
    farInput_actual (x := (i, u, t)) start
  rw [actual]
  exact h

/-- A chamber containing every free input that satisfies its finite strict inequalities over one closed ordinary ball,
in a chart whose free room contains the positive orthant, gives far free inputs to a core containing it.
Source: `02-flags.tex:197–259,288–336`; `03-separation.tex:78–112`; `04-calculus.tex:46–72`. -/
theorem farPathFree_of_chamber {Tag I : Type} [Fintype I] {K : PacketCore Tag F n b}
    (C : RealFlagCoordinates F n b) {r : ℝ} (radius : 0 < r)
    (ordinary : Metric.closedBall b r ⊆ C.ordinaryDomain)
    (full : ∀ v : Space k, (∀ j, 0 < v j) → v ∈ C.freeDomain)
    (f : I → Space (n + k) → ℝ) (lower : I → ℝ) (affine : ∀ i, FlagAffine C (f i))
    (seed : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (realFlagFixedFreePoint C q t))
    (room : ∀ v ∈ C.freeDomain, (∀ t ∈ Metric.closedBall b r, ∀ i,
      lower i < f i (Fin.append t v)) → v ∈ K.freeDomain) :
    FarPathFree F b K.freeDomain :=
  FarPathFree.of_chamber C radius ordinary ((farPathFree_positive F b).mono fun v hv => full v hv) f lower affine
    seed room

#print axioms leadingChain_unique
#print axioms leadingChild_le_of_le
#print axioms dependent_successor_ratio_of_family_rules
#print axioms farScale_cap
#print axioms farScale_ordered
#print axioms chamber_along
#print axioms FarPathFree.of_chamber
#print axioms farPathFree_of_chamber

end Hilbert16.LocalElimination
