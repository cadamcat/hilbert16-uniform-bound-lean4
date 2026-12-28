import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Addition of actual recursive source remainder controls -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem polyTransitionSources_transitive_add_helper (A : PacketTuple C s)
    (sign : Bool) (j : Fin m) (p q r : PacketPolynomial s)
    (α β γ : Space j.val) (M N L : ℝ)
    (hq : (q, β, N) ∈ polyTransitionSources A sign p j α M)
    (hr : (r, γ, L) ∈ polyTransitionSources A sign q j β N) :
    (r, γ, L) ∈ polyTransitionSources A sign p j α M := by
  induction p generalizing q r α β γ M N L with
  | constant c =>
      change (q, β, N) ∈ [(.constant c, α, M)] at hq
      have hqeq := List.mem_singleton.mp hq
      rcases Prod.mk.inj hqeq with ⟨hq₁, hq₂⟩
      rcases Prod.mk.inj hq₂ with ⟨hq₂₁, hq₂₂⟩
      subst q
      subst β
      subst N
      change (r, γ, L) ∈ [(.constant c, α, M)] at hr
      exact hr
  | input e =>
      change (q, β, N) ∈ [(.input e, α, M)] at hq
      have hqeq := List.mem_singleton.mp hq
      rcases Prod.mk.inj hqeq with ⟨hq₁, hq₂⟩
      rcases Prod.mk.inj hq₂ with ⟨hq₂₁, hq₂₂⟩
      subst q
      subst β
      subst N
      change (r, γ, L) ∈ [(.input e, α, M)] at hr
      exact hr
  | add f g ihf ihg =>
      change (q, β, N) ∈
        (.add f g, α, M) ::
          (polyTransitionSources A sign f j α M ++ polyTransitionSources A sign g j α M) at hq
      rcases List.mem_cons.mp hq with hself | hchildren
      · rcases Prod.mk.inj hself with ⟨hq₁, hq₂⟩
        rcases Prod.mk.inj hq₂ with ⟨hq₂₁, hq₂₂⟩
        subst q
        subst β
        subst N
        exact hr
      · rcases List.mem_append.mp hchildren with hqf | hqg
        · have htrans := ihf q r α β γ M N L hqf hr
          change (r, γ, L) ∈
            (.add f g, α, M) ::
              (polyTransitionSources A sign f j α M ++ polyTransitionSources A sign g j α M)
          apply List.mem_cons.mpr
          exact Or.inr (List.mem_append_left _ htrans)
        · have htrans := ihg q r α β γ M N L hqg hr
          change (r, γ, L) ∈
            (.add f g, α, M) ::
              (polyTransitionSources A sign f j α M ++ polyTransitionSources A sign g j α M)
          apply List.mem_cons.mpr
          exact Or.inr (List.mem_append_right _ htrans)
  | mul f g ihf ihg =>
      change (q, β, N) ∈
        (.mul f g, α, M) ::
          ((rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α).toList.flatMap
            fun u => polyTransitionSources A sign f j u.1
                (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j u.2) + 1) ++
              polyTransitionSources A sign g j u.2
                (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j u.1) + 1)) at hq
      rcases List.mem_cons.mp hq with hself | hchildren
      · rcases Prod.mk.inj hself with ⟨hq₁, hq₂⟩
        rcases Prod.mk.inj hq₂ with ⟨hq₂₁, hq₂₂⟩
        subst q
        subst β
        subst N
        exact hr
      · rcases List.mem_flatMap.mp hchildren with ⟨u, hu, hfiber⟩
        rcases List.mem_append.mp hfiber with hqf | hqg
        · have htrans := ihf q r u.1 β γ
            (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j u.2) + 1)
            N L hqf hr
          change (r, γ, L) ∈
            (.mul f g, α, M) ::
              ((rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α).toList.flatMap
                fun u' => polyTransitionSources A sign f j u'.1
                    (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j u'.2) + 1) ++
                  polyTransitionSources A sign g j u'.2
                    (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j u'.1) + 1))
          apply List.mem_cons.mpr
          apply Or.inr
          apply List.mem_flatMap.mpr
          exact ⟨u, hu, List.mem_append_left _ htrans⟩
        · have htrans := ihg q r u.2 β γ
            (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j u.1) + 1)
            N L hqg hr
          change (r, γ, L) ∈
            (.mul f g, α, M) ::
              ((rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α).toList.flatMap
                fun u' => polyTransitionSources A sign f j u'.1
                    (max 0 M - min 0 (childLowerBound (polyRawFamily A g).tree sign j u'.2) + 1) ++
                  polyTransitionSources A sign g j u'.2
                    (max 0 M - min 0 (childLowerBound (polyRawFamily A f).tree sign j u'.1) + 1))
          apply List.mem_cons.mpr
          apply Or.inr
          apply List.mem_flatMap.mpr
          exact ⟨u, hu, List.mem_append_right _ htrans⟩

/- Source: 04-calculus.tex:291–309.
Join the two control thresholds and add their nonnegative constants. For
an actual (.add f g,alpha,M), use polyTransitionSources_transitive and
the two immediate list memberships to obtain f and g at exactly alpha,M.
Unfold source wrappers and use the existing nonterminal/terminal add_eq
identities, then the triangle inequality. Fringe overlap supplies the
nonterminal child domain; the actual recursive terminal coefficient
domains are produced by polyOrdinarySourceRoom_recursiveTerminal_compact
and preparation refinement. No independent sub-expression preparation.
-/
/-- Addition preserves uniform controls over actual source occurrences.
Source: 04-calculus.tex:291–309. -/
theorem polySourceRemainderControl_add (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (f g : PacketPolynomial s)
    (Cf : PolySourceRemainderControl A p hsrc A_base E_base B_base f)
    (Cg : PolySourceRemainderControl A p hsrc A_base E_base B_base g) :
    Nonempty (PolySourceRemainderControl A p hsrc A_base E_base B_base (.add f g)) := by
  let H : RateThreshold m := ⟨Cf.threshold.comparisons ++ Cg.threshold.comparisons⟩
  let K : ℝ := Cf.constant + Cg.constant
  have hsourcef : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (α : Space t.band.val) (M : ℝ),
      (.add f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget →
      (f, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget := by
    intro t ht α M hq
    have hchild : (f, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign (.add f g)
        t.band α M := by
      apply List.mem_cons.mpr
      exact Or.inr (List.mem_append_left _
        (polyTransitionSources_self A.toPacketTuple f t.sign t.band α M))
    exact polyTransitionSources_transitive_add_helper A.toPacketTuple t.sign t.band p
      (.add f g) f t.prefixValues α α t.budget M M hq hchild
  have hsourceg : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (α : Space t.band.val) (M : ℝ),
      (.add f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget →
      (g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget := by
    intro t ht α M hq
    have hchild : (g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign (.add f g)
        t.band α M := by
      apply List.mem_cons.mpr
      exact Or.inr (List.mem_append_right _
        (polyTransitionSources_self A.toPacketTuple g t.sign t.band α M))
    exact polyTransitionSources_transitive_add_helper A.toPacketTuple t.sign t.band p
      (.add f g) g t.prefixValues α α t.budget M M hq hchild
  have hterminalDomain : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
      (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
      (hq : (.add f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
        t.prefixValues t.budget),
      ∀ (c : ℝ), c ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.add f g)).tree t.sign t.band α M).terms →
      ∀ i z, z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        (A_base.test i).ordinary.value z ∈
          (polyTerminalCoefficient A.toPacketTuple (.add f g) t.sign
            (castLeaf (PacketLabel.child t.band α c) hlast)).domain := by
    intro t ht hlast α M hq c hc i z hz
    let S := polyTransitionClosure A.toPacketTuple p R
    let O := polyOrdinarySourceRequest A.toPacketTuple p S
    let P := commonSourcePreparation A O
    have hOQ : O.Refines Q := by
      exact P.refines.trans hsrc
    have hord : (A_base.test i).ordinary.value z ∈
        (polyOrdinarySourceRoom A.toPacketTuple p S).larger := by
      have hzdom : z ∈ ((A_base.test i).geometry.room t.sign t.band).domain := hz.1
      rcases hOQ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
      exact hlarge ((A_base.test i).room_ordinary_range hzdom).2
    obtain ⟨Kdom, hKcompact, hRoom, hterm⟩ :=
      polyOrdinarySourceRoom_recursiveTerminal_compact A.toPacketTuple p S
    have htS : t ∈ S.transitions := by
      simpa [S, polyTransitionClosure] using ht
    have hK : (A_base.test i).ordinary.value z ∈ Kdom := hRoom hord
    have hdom := hterm t htS hlast (.add f g) α M hq c hc
    exact hdom hK
  refine ⟨{
    threshold := H
    constant := K
    constant_nonnegative := by dsimp [K]; exact add_nonneg Cf.constant_nonnegative Cg.constant_nonnegative
    exponents := by
      intro e he
      change e ∈ Cf.threshold.comparisons ++ Cg.threshold.comparisons at he
      rcases List.mem_append.mp he with he | he
      · exact Cf.exponents e he
      · exact Cg.exponents e he
    nonterminal := ?_
    terminal := ?_
  }⟩
  · intro t ht hj α M hq i word hw z hz hbase hready
    have hqf := hsourcef t ht α M hq
    have hqg := hsourceg t ht α M hq
    have hreadyf : Cf.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hreadyg : Cg.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hadd : polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj
          (.add f g) α M hq word z =
        polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f α M hqf word z +
        polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g α M hqg word z := by
      unfold polySourceNonterminalRemainderJet
      have hzNext := polyOperandFringe_mem A.toPacketTuple A.evaluationMap p R Q
        hsrc (E_base i) t.sign t.band hz hbase.2
      exact polySubNonterminalTransitionRemainderJet_add_eq A.toPacketTuple A.evaluationMap
        p R Q hsrc (E_base i) ⟨t.sign, t.band, α, M⟩ hj f g
        (source_parent_prefixes A.toPacketTuple p R t ht (.add f g) α M hq)
        (source_child_prefixes A.toPacketTuple p R t ht (.add f g) α M hq)
        word hzNext
    calc
      ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj
          (.add f g) α M hq word z‖ =
          ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f α M hqf word z +
            polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g α M hqg word z‖ :=
        congrArg norm hadd
      _ ≤ ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj f α M hqf word z‖ +
          ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj g α M hqg word z‖ :=
        norm_add_le _ _
      _ ≤ Cf.constant * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Cg.constant * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add (Cf.nonterminal t ht hj α M hqf i word hw z hz hbase hreadyf)
          (Cg.nonterminal t ht hj α M hqg i word hw z hz hbase hreadyg)
      _ = K * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [K]
        ring
  · intro t ht hlast α M hq i word hw z hz hbase hready
    have hqf := hsourcef t ht α M hq
    have hqg := hsourceg t ht α M hq
    have hreadyf : Cf.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hreadyg : Cg.threshold.Ready (A_base.test i).path z.re := by
      intro e he
      exact hready e (by simp [H, he])
    have hadd : polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast
          (.add f g) α M hq word z =
        polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f α M hqf word z +
        polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g α M hqg word z := by
      unfold polySourceTerminalRemainderJet
      exact polySubTerminalTransitionRemainderJet_add_eq A.toPacketTuple A.evaluationMap
        p R Q hsrc (E_base i) ⟨t.sign, t.band, α, M⟩ hlast f g
        (source_parent_prefixes A.toPacketTuple p R t ht (.add f g) α M hq)
        word (fun c hc => hterminalDomain t ht hlast α M hq c hc i z hz)
    calc
      ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast
          (.add f g) α M hq word z‖ =
          ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f α M hqf word z +
            polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g α M hqg word z‖ :=
        congrArg norm hadd
      _ ≤ ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f α M hqf word z‖ +
          ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g α M hqg word z‖ :=
        norm_add_le _ _
      _ ≤ Cf.constant * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Cg.constant * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add (Cf.terminal t ht hlast α M hqf i word hw z hz hbase hreadyf)
          (Cg.terminal t ht hlast α M hqg i word hw z hz hbase hreadyg)
      _ = K * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        dsimp [K]
        ring

end Hilbert16.PacketCalculus.SourceAlgebra
