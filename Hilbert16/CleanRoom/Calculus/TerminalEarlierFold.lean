import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeReindex
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The finite pass over earlier children

Each successive upgrade may discard finitely many starting members. The
remaining members keep their exact tests, coupled bounds, and the already
established upgrades of the smaller children.
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}

/-- A tail leaves all the tests and selected histories unchanged at its
indices. It also retains the thresholds of the original coupled bounds. -/
structure UniformPrefixTail (P Q : UniformPrefixFamily D p ell) (N : ℕ) : Prop where
  request : Q.request = P.request
  source : HEq Q.source (P.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N))
  control_threshold : Q.coupling.control.far.threshold = P.coupling.control.far.threshold
  bounds_threshold : Q.coupling.coupled.bounds.threshold = P.coupling.coupled.bounds.threshold

namespace UniformPrefixTail

variable {P Q T : UniformPrefixFamily D p ell} {N M : ℕ}

private theorem reindex_congr {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R)
    {f g : ℕ → ℕ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) (eq : f = g) :
    S.reindexCofinal f hf = S.reindexCofinal g hg := by
  subst g
  rfl

theorem refl (P : UniformPrefixFamily D p ell) : UniformPrefixTail P P 0 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  have ids : (fun i : ℕ => i + 0) = id := funext Nat.add_zero
  apply heq_of_eq
  rw [reindex_congr P.source _ tendsto_id ids]
  cases P.source
  rfl

theorem trans (hPQ : UniformPrefixTail P Q N) (hQT : UniformPrefixTail Q T M) :
    UniformPrefixTail P T (M + N) := by
  refine ⟨hQT.request.trans hPQ.request, hQT.source.trans ?_,
    hQT.control_threshold.trans hPQ.control_threshold, hQT.bounds_threshold.trans hPQ.bounds_threshold⟩
  rcases P with ⟨R, S, coupling, window, clock, offset, cert⟩
  rcases Q with ⟨R', S', coupling', window', clock', offset', cert'⟩
  have eq := hPQ.request
  dsimp only at eq
  subst R'
  have source := hPQ.source
  dsimp only at source ⊢
  rw [eq_of_heq source]
  have indices : (fun i : ℕ => i + (M + N)) = fun i => (i + M) + N := by
    funext i
    rw [Nat.add_assoc]
  apply heq_of_eq
  rw [reindex_congr S _ ((tendsto_add_atTop_nat N).comp (tendsto_add_atTop_nat M)) indices]
  rfl

/-- The selected histories, paths and readiness inventory of the parent
are retained under an exact cofinal restriction. -/
theorem upgrade (tail : UniformPrefixTail P Q N) {c : ℝ} (U : UniformChildUpgrade P c) :
    ∃ V : UniformChildUpgrade Q c, V.precision = U.precision ∧ V.epsilon = U.epsilon ∧ V.far = U.far := by
  rcases P with ⟨R, S, coupling, window, clock, offset, cert⟩
  rcases Q with ⟨R', S', coupling', window', clock', offset', cert'⟩
  have eq := tail.request
  dsimp only at eq
  subst R'
  have source := eq_of_heq tail.source
  dsimp only at source
  subst S'
  let P₀ : UniformPrefixFamily D p ell := ⟨R, S, coupling, window, clock, offset, cert⟩
  let Q₀ : UniformPrefixFamily D p ell :=
    ⟨R, S.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N), coupling', window', clock', offset', cert'⟩
  have histories (i : ℕ) : (P₀.member (i + N)).history = (Q₀.member i).history := by
    rw [P₀.coupling.history (i + N), Q₀.coupling.history i]
    rfl
  exact Hilbert16.CleanRoom.UniformChildUpgrade.exists_on_cofinal (A := P₀) (B := Q₀) U (fun i => i + N)
    (fun _ => rfl) (fun _ h => h) histories tail.bounds_threshold

end UniformPrefixTail

/-- Complete the earlier-child upgrades in increasing order. The clock
budget of each child is fixed before the input family. The step only
needs its own smaller children, and may pass to a tail. -/
theorem earlierUpgrades_on_tail (a : ℝ) (clock : ℝ → ℝ)
    (step : ∀ c ∈ earlierChildSet C p ell a, ∀ P : UniformPrefixFamily D p ell,
      ∀ U : UniformEarlierUpgrades P c,
        (∀ t (ht : t ∈ earlierChildSet C p ell c), clockValue (U t ht).far ≤ clock t) →
        ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (V : UniformChildUpgrade Q c),
          UniformPrefixTail P Q N ∧ clockValue V.far ≤ clock c)
    (P : UniformPrefixFamily D p ell) :
    ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell) (U : UniformEarlierUpgrades Q a),
      UniformPrefixTail P Q N ∧ ∀ c (hc : c ∈ earlierChildSet C p ell a), clockValue (U c hc).far ≤ clock c := by
  classical
  let keys := (earlierChildSet_finite C p ell a).toFinset
  have key_iff (c : ℝ) : c ∈ keys ↔ c ∈ earlierChildSet C p ell a := Set.Finite.mem_toFinset _
  let closed (s : Finset ℝ) := ∀ c ∈ s, ∀ t ∈ keys, t < c → t ∈ s
  let done (s : Finset ℝ) := ∃ (N : ℕ) (Q : UniformPrefixFamily D p ell)
    (U : ∀ c ∈ s, UniformChildUpgrade Q c),
      UniformPrefixTail P Q N ∧ ∀ c (hc : c ∈ s), clockValue (U c hc).far ≤ clock c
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
        have tKey : t ∈ keys := (key_iff t).mpr ⟨ht.1, Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp ht.2) (Set.mem_Iio.mp ((key_iff c).mp hc).2))⟩
        have old := down c (Finset.mem_insert_self _ _) t tKey ht.2
        exact (Finset.mem_insert.mp old).resolve_left (ne_of_lt ht.2)
      obtain ⟨M, T, V, next, bound⟩ := step c ((key_iff c).mp hc) Q (fun t ht => U t (needed t ht))
        (fun t ht => bounds t (needed t ht))
      have restricted (t : ℝ) (ht : t ∈ s) :
          ∃ W : UniformChildUpgrade T t, W.far = (U t ht).far := by
        obtain ⟨W, _, _, h⟩ := next.upgrade (U t ht)
        exact ⟨W, h⟩
      choose former same using restricted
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
      · rw [same]
        exact bounds _ _
  obtain ⟨N, Q, U, tail, bound⟩ := fold keys (fun _ h => h) (fun _ _ _ h _ => h)
  exact ⟨N, Q, fun c hc => U c ((key_iff c).mpr hc), tail, fun c hc => bound c ((key_iff c).mpr hc)⟩

#print axioms UniformPrefixTail.refl
#print axioms UniformPrefixTail.trans
#print axioms UniformPrefixTail.upgrade
#print axioms earlierUpgrades_on_tail

end Hilbert16.CleanRoom
