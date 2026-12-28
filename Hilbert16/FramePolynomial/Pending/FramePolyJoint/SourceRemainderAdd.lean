import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionAddition
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceListTransitive
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Addition of remainder controls at recursive source occurrences

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

include hsrc hXO in
/-- Actual ordinary values lie in every retained recursive terminal coefficient domain. -/
theorem frameSourceTerminalCoefficient_domain
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A q).tree
      t.sign t.band α M).terms) (i : ι) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain) :
    (T.test i).ordinary.value z ∈ (polyTerminalCoefficient A q t.sign
      (castLeaf (PacketLabel.child t.band α a) hlast)).domain := by
  let S := polyTransitionClosure A p R
  have hSO : (polyOrdinarySourceRequest A p S).Refines O := hsrc.trans hXO
  have hord : (T.test i).ordinary.value z ∈ (polyOrdinarySourceRoom A p S).larger := by
    rcases hSO with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
    exact hlarge ((T.test i).room_ordinary_range hz).2
  obtain ⟨K, hKcompact, hRoom, hterm⟩ :=
    polyOrdinarySourceRoom_recursiveTerminal_compact A p S
  have htS : t ∈ S.transitions := by
    simpa [S, polyTransitionClosure] using ht
  exact hterm t htS hlast q α M hq a ha (hRoom hord)

/-- Addition preserves uniform remainder control on the original input family. -/
theorem frameSourceRemainderControl_add (Hbase : RateThreshold m) (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase g) :
    ∃ W : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase (.add f g),
      W.threshold = ⟨Cf.threshold.comparisons ++ Cg.threshold.comparisons⟩ := by
  let H : RateThreshold m := ⟨Cf.threshold.comparisons ++ Cg.threshold.comparisons⟩
  let K : ℝ := Cf.constant + Cg.constant
  have hsourcef : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (α : Space t.band.val) (M : ℝ),
      (.add f g, α, M) ∈ polyTransitionSources A t.sign p t.band
        t.prefixValues t.budget →
      (f, α, M) ∈ polyTransitionSources A t.sign p t.band
        t.prefixValues t.budget := by
    intro t ht α M hq
    have hchild : (f, α, M) ∈ polyTransitionSources A t.sign (.add f g)
        t.band α M := by
      apply List.mem_cons.mpr
      exact Or.inr (List.mem_append_left _
        (polyTransitionSources_self A f t.sign t.band α M))
    exact polyTransitionSources_transitive A t.sign t.band p
      (.add f g) f t.prefixValues α α t.budget M M hq hchild
  have hsourceg : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (α : Space t.band.val) (M : ℝ),
      (.add f g, α, M) ∈ polyTransitionSources A t.sign p t.band
        t.prefixValues t.budget →
      (g, α, M) ∈ polyTransitionSources A t.sign p t.band
        t.prefixValues t.budget := by
    intro t ht α M hq
    have hchild : (g, α, M) ∈ polyTransitionSources A t.sign (.add f g)
        t.band α M := by
      apply List.mem_cons.mpr
      exact Or.inr (List.mem_append_right _
        (polyTransitionSources_self A g t.sign t.band α M))
    exact polyTransitionSources_transitive A t.sign t.band p
      (.add f g) g t.prefixValues α α t.budget M M hq hchild
  refine ⟨{
    threshold := H
    constant := K
    constant_nonnegative := by dsimp [K]; exact add_nonneg Cf.constant_nonnegative Cg.constant_nonnegative
    expressions := by
      intro e he
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons at he
      rcases List.mem_append.mp he with he | he
      · exact Cf.expressions e he
      · exact Cg.expressions e he
    nonterminal := ?_
    terminal := ?_
  }, rfl⟩
  · intro t ht hj α M hq i word hw z hz parentD hzNext hbase hready
    have hqf := hsourcef t ht α M hq
    have hqg := hsourceg t ht α M hq
    have hreadyf : Cf.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hreadyg : Cg.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hadd : frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj
          (.add f g) α M hq word z =
        frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f α M hqf word z +
        frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g α M hqg word z := by
      unfold frameSourceNonterminalRemainderJet
      exact frameSubNonterminalRemainderJet_add_eq A X O hXO T context source bands i ⟨t.sign, t.band, α, M⟩ hj f g
        (frameSourceParentPrefixes A p R X hsrc t ht (.add f g) α M hq)
        (frameSourceChildFringePrefixes A p R X hsrc t ht hj (.add f g) α M hq)
        word hzNext
    calc
      ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj
          (.add f g) α M hq word z‖ =
          ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f α M hqf word z +
            frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g α M hqg word z‖ :=
        congrArg norm hadd
      _ ≤ ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f α M hqf word z‖ +
          ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g α M hqg word z‖ :=
        norm_add_le _ _
      _ ≤ Cf.constant * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Cg.constant * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add (Cf.nonterminal t ht hj α M hqf i word hw z hz parentD hzNext hbase hreadyf)
          (Cg.nonterminal t ht hj α M hqg i word hw z hz parentD hzNext hbase hreadyg)
      _ = K * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [K]
        ring
  · intro t ht hlast α M hq i word hw z hz parentD hbase hready
    have hqf := hsourcef t ht α M hq
    have hqg := hsourceg t ht α M hq
    have hreadyf : Cf.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hreadyg : Cg.threshold.Ready (T.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hadd : frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast
          (.add f g) α M hq word z =
        frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f α M hqf word z +
        frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g α M hqg word z := by
      unfold frameSourceTerminalRemainderJet
      exact frameSubTerminalRemainderJet_add_eq A X O hXO T context source bands i ⟨t.sign, t.band, α, M⟩ hlast f g
        (frameSourceParentPrefixes A p R X hsrc t ht (.add f g) α M hq)
        word (fun c hc => frameSourceTerminalCoefficient_domain A p R X O hsrc hXO T t ht hlast (.add f g) α M hq c hc i z hz.1)
    calc
      ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast
          (.add f g) α M hq word z‖ =
          ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f α M hqf word z +
            frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g α M hqg word z‖ :=
        congrArg norm hadd
      _ ≤ ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f α M hqf word z‖ +
          ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g α M hqg word z‖ :=
        norm_add_le _ _
      _ ≤ Cf.constant * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Cg.constant * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add (Cf.terminal t ht hlast α M hqf i word hw z hz parentD hbase hreadyf)
          (Cg.terminal t ht hlast α M hqg i word hw z hz parentD hbase hreadyg)
      _ = K * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [K]
        ring

end Hilbert16.FramePolynomial
