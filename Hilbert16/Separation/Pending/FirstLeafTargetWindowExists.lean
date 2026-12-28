import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.ConvergentRealSubsequence
import Hilbert16.Separation.Pending.FirstLeafExtractedWindow
import Hilbert16.Separation.Pending.FirstLeafTerminalFamily
import Hilbert16.Separation.Pending.TerminalSubfamily
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-!
# One target window from a slow history family through the targets

A target sequence passed, along strictly increasing indices, by a controlled family of selected
histories that is slow on a common strip gives one first-leaf target window: the common core
turns the family into a controlled terminal family, a further subsequence makes the ordinary
anchor inputs converge, and the slow strips give the ordinary window. The normalized central
values are the exact finite-chain normalizations at the actual targets.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem terminal_isolation_next_eq {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') : I.next = I'.next := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  exact congrArg TerminalIsolation.next (eq_of_heq hI)

private theorem terminal_isolation_value_eq {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (sign : Bool) (z : ℂ) : I.value sign z = I'.value sign z := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  exact congrArg (fun J => J.value sign z) (eq_of_heq hI)

private theorem terminal_isolation_coupledInterior_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (z : ℂ) (first : Fin m)
    (hz : z ∈ coupledInterior I'.next.test.geometry true first p) :
    z ∈ coupledInterior I.next.test.geometry true first p := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  have h_eq : I = I' := eq_of_heq hI
  rw [h_eq]
  exact hz

private theorem terminal_isolation_terminalCoupledDomain_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (z : ℂ)
    (hz : z ∈ terminalCoupledDomain I'.narrowing.geometry true p) :
    z ∈ terminalCoupledDomain I.narrowing.geometry true p := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  have h_eq : I = I' := eq_of_heq hI
  rw [h_eq]
  exact hz

private theorem samePacketPath_input_eq {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

/-- One first-leaf target window through a slow history family along the targets, anchored at its
working anchors and passing through the targets one nonnegative receding lead later.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790. -/
theorem exists_first_leaf_target_window (D : PacketData C) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (successors : PacketSuccessorFamilies D)
    (R₀ : PacketRequest m n k b) (no_joins : (D.plan R₀).working.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : (D.plan R₀).working.ordinary.larger ⊆ K)
    (terminalRoom : TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) K)
    (itemRoom : FirstLeafItemRoom C ν K)
    {R : PacketRequest m n k b} (T : PacketTargets C R) (indices : ℕ → ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hindices : StrictMono (indices ∘ φ))
    (T₁ : PacketTargets C (D.plan R₀).working)
    (point : ∀ q, T₁.point q = T.point (indices (φ q)))
    (lift : ∀ q, T₁.lift q = T.lift (indices (φ q)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (lead : ℕ → ℝ) (hlead : ∀ q, 0 ≤ lead q)
    (hlead_top : Tendsto lead atTop atTop) (S : ControlledHistoryFamily D (D.plan R₀).working)
    (hS : D.uniform_forward_anchors.certified (D.plan R₀).working S)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (input : ∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
      fun j => (T₁.point (σ q) j : ℂ))
    (lifts : ∀ q, (S.evaluation q).lift true C.firstBand = T₁.lift (σ q))
    (slow : S.SlowStrips) :
    Nonempty (FirstLeafTargetWindow C D ν T indices) := by
  classical
  let W := (D.plan R₀).working
  let last := packetLastBand C
  obtain ⟨Λ, hΛ⟩ := first_leaf_controlled_terminal_family D ν first successors W S hS no_joins anchored
    K hK room terminalRoom itemRoom
  obtain ⟨N, chain, T₀, hselected, hisolated, hanchor, hcompact, hsame, hlifts,
    hinner, hterminal⟩ := hΛ lead (hlead_top.eventually_ge_atTop Λ)
  let x : ℕ → Space n := fun q j => T₁.point (σ (q + N)) (Fin.castAdd k j)
  have hx : ∀ q, (fun j => (x q j : ℂ)) ∈ K := by
    intro q
    have hrange : (fun j => (x q j : ℂ)) ∈ W.ordinary.smaller := by
      simpa [x] using T₁.ordinary_range (σ (q + N))
    exact room (W.ordinary.closure_inside (subset_closure hrange))
  obtain ⟨σ', t, hσ', htK, hconv⟩ := exists_convergent_real_subsequence x K hK hx
  obtain ⟨T', hTselected, hTisolated, hTanchor, hTcompact⟩ :=
    exists_terminal_subfamily T₀ σ' hσ'

  have hT₀next_eq (q : ℕ) : (T₀.isolated q).next = (chain q).terminal.next :=
    terminal_isolation_next_eq (hselected q) (hisolated q)
  have hTnext_eq (q : ℕ) : (T'.isolated q).next = (T₀.isolated (σ' q)).next :=
    terminal_isolation_next_eq (hTselected q) (hTisolated q)

  have hcoord (q : ℕ) (j : Fin n) :
      (S.family.test (q + N)).ordinary.value
          (((S.family.test (q + N)).workingAnchor + lead (q + N) : ℝ) : ℂ) j =
        (x q j : ℂ) := by
    have h := congrFun (input (q + N)) (Fin.castAdd k j)
    simpa only [PacketTest.input, Fin.append_left, x] using h
  have hlimit : Tendsto
      (fun q => (S.family.test (σ' q + N)).ordinary.value
        (((S.family.test (σ' q + N)).workingAnchor + lead (σ' q + N) : ℝ) : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))) := by
    have hseq :
        (fun q => (S.family.test (σ' q + N)).ordinary.value
          (((S.family.test (σ' q + N)).workingAnchor + lead (σ' q + N) : ℝ) : ℂ)) =
        (fun q => fun j => (x (σ' q) j : ℂ)) := by
      funext q
      funext j
      exact hcoord (σ' q) j
    rw [hseq]
    exact hconv

  have htroom : (fun j => (t j : ℂ)) ∈ T'.ordinaryCompact := by
    rw [hTcompact, hcompact]
    exact htK
  have hwindow : TerminalOrdinaryWindow T' t :=
    first_leaf_extracted_window S N T₀ T' lead hlead_top hanchor hsame σ' hσ'
      hTselected hTisolated hTanchor t htroom hlimit slow

  let ψ : ℕ → ℕ := fun q => φ (σ (σ' q + N))
  let θ : ℕ → ℕ := fun q => σ (σ' q + N)
  have hshift : StrictMono (fun q : ℕ => σ' q + N) :=
    fun q r hqr => Nat.add_lt_add_right (hσ' hqr) N
  have hθ : StrictMono θ := hσ.comp hshift
  have hψ : StrictMono ψ := hφ.comp hθ
  have hordinary_converges : Tendsto
      (fun q => fun j => (T.point (indices (ψ q)) (Fin.castAdd k j) : ℂ))
      atTop (𝓝 (fun j => (t j : ℂ))) := by
    have hseq :
        (fun q => fun j => (T.point (indices (ψ q)) (Fin.castAdd k j) : ℂ)) =
        (fun q => fun j => (x (σ' q) j : ℂ)) := by
      funext q
      funext j
      dsimp [ψ, x]
      have hpoint := congrFun (point (σ (σ' q + N))).symm
        (Fin.castAdd k j)
      exact congrArg (fun y : ℝ => (y : ℂ)) hpoint
    rw [hseq]
    exact hconv

  have hinput_target (q : ℕ) :
      (chain (σ' q)).terminal.next.test.input (T'.anchor q : ℂ) =
        fun j => (T.point (indices (ψ q)) j : ℂ) := by
    rw [← hT₀next_eq (σ' q), hTanchor q, hanchor (σ' q)]
    have heq := samePacketPath_input_eq (S.family.test (σ' q + N))
      ((T₀.isolated (σ' q)).next.test) (hsame (σ' q))
    rw [← heq, input (σ' q + N)]
    funext j
    dsimp [ψ]
    rw [point (σ (σ' q + N))]

  have hlift_target (q : ℕ) :
      ((chain (σ' q)).terminal.next.evaluation ()).lift true C.firstBand =
        T.lift (indices (ψ q)) := by
    rw [← hT₀next_eq (σ' q), hlifts (σ' q), lifts (σ' q + N), lift (σ (σ' q + N))]

  have hinner_target (q : ℕ) :
      ((T'.anchor q : ℝ) : ℂ) ∈ coupledInterior
        (chain (σ' q)).terminal.next.test.geometry true C.firstBand last := by
    rw [hTanchor q]
    exact terminal_isolation_coupledInterior_mem (hselected (σ' q)).symm
      (hisolated (σ' q)).symm (T₀.anchor (σ' q) : ℂ) C.firstBand (hinner (σ' q))
  have hdomain_target (q : ℕ) :
      ((T'.anchor q : ℝ) : ℂ) ∈ terminalCoupledDomain
        (chain (σ' q)).terminal.narrowing.geometry true last := by
    rw [hTanchor q]
    exact terminal_isolation_terminalCoupledDomain_mem (hselected (σ' q)).symm
      (hisolated (σ' q)).symm (T₀.anchor (σ' q) : ℂ) (hterminal (σ' q))
  have hterminal_mem (q : ℕ) :
      ((T'.anchor q : ℝ) : ℂ) ∈
        terminalCoupledDomain (T'.isolated q).narrowing.geometry true last := by
    rw [hTanchor q]
    exact terminal_isolation_terminalCoupledDomain_mem (hTselected q) (hTisolated q)
      (T₀.anchor (σ' q) : ℂ) (hterminal (σ' q))
  have hnorm (q : ℕ) :
      (chain (σ' q)).terminal.value true (T'.anchor q : ℂ) =
        T.normalizedValue ν (indices (ψ q)) :=
    FirstLeafIsolation.normalized_at_target (chain (σ' q)) T (indices (ψ q))
      (T'.anchor q : ℂ) (hinput_target q) (hlift_target q) (hinner_target q) (hdomain_target q)

  refine ⟨{
    subsequence := ψ
    strictMono := hψ
    actual_indices := hindices.comp hθ
    supply := D.pathSupply
    seed := fun q => S.history (σ' q + N)
    seed_no_joins := ?_
    chain := fun q => chain (σ' q)
    family := T'
    selected_chain := ?_
    isolated_chain := ?_
    limit := t
    coefficient_room := ?_
    ordinary_converges := hordinary_converges
    window := hwindow
    anchor_input := ?_
    anchor_lift := ?_
    normalized_value := ?_
  }⟩
  · intro q
    rw [S.request (σ' q + N)]
    exact no_joins
  · intro q
    exact (hTselected q).trans (hselected (σ' q))
  · intro q
    exact (hTisolated q).trans (hisolated (σ' q))
  · have ha : exponentCoordinates m ν last <
        max 0 (childBudget (exponentCoordinates m ν last)) + 1 := by
      have hm : exponentCoordinates m ν last ≤ max (exponentCoordinates m ν last) 0 :=
        le_max_left _ _
      have h0 : 0 ≤ max (exponentCoordinates m ν last) 0 + 1 := by
        linarith [le_max_right (exponentCoordinates m ν last) 0]
      rw [childBudget, max_eq_right h0]
      linarith
    have hroom' := terminalRoom.1 true (exponentCoordinates m ν last) (Or.inl rfl) ha.le
    have hupd : Function.update (exponentCoordinates m ν) last
        (exponentCoordinates m ν last) = exponentCoordinates m ν :=
      Function.update_eq_self last (exponentCoordinates m ν)
    rw [hupd] at hroom'
    exact hroom' htK
  · intro q
    have heq := samePacketPath_input_eq (S.family.test (σ' q + N))
      ((T₀.isolated (σ' q)).next.test) (hsame (σ' q))
    rw [hTnext_eq q, hTanchor q, hanchor (σ' q), ← heq, input (σ' q + N)]
    funext j
    dsimp [ψ]
    rw [point (σ (σ' q + N))]
  · intro q
    rw [hTnext_eq q, hlifts (σ' q),
      lifts (σ' q + N), lift (σ (σ' q + N))]
  · intro q
    calc
      T'.value q (T'.anchor q : ℂ) =
          (T'.isolated q).value true (T'.anchor q : ℂ) := by
            dsimp [ControlledTerminalFamily.value]
            rw [if_pos (hterminal_mem q)]
      _ = (T₀.isolated (σ' q)).value true (T'.anchor q : ℂ) :=
            terminal_isolation_value_eq (hTselected q) (hTisolated q) true (T'.anchor q : ℂ)
      _ = (chain (σ' q)).terminal.value true (T'.anchor q : ℂ) :=
            terminal_isolation_value_eq (hselected (σ' q)) (hisolated (σ' q)) true
              (T'.anchor q : ℂ)
      _ = T.normalizedValue ν (indices (ψ q)) := hnorm q

end Hilbert16.Separation
