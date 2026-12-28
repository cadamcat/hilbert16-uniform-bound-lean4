import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExtractedWindow
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Extraction
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Subfamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One first-leaf target window through a slow history family along the targets, anchored at its
working anchors and passing through the targets one nonnegative receding lead later.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1427; 04-calculus.tex:704–790. -/
theorem target_window_of_terminal_family (D : PacketData C) (ν : Retest.FlagExponent m)
    (R₀ : PacketRequest m n k b) (no_joins : (D.plan R₀).working.retainedJoins = ∅)
    (K : Set (ComplexSpace n)) (hK : IsCompact K) (room : (D.plan R₀).working.ordinary.larger ⊆ K)
    (coefficientRoom : K ⊆ (C.coefficient true (exponentCoordinates m ν)).domain)
    {R : PacketRequest m n k b} (T : PacketTargets C R) (indices : ℕ → ℕ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hindices : StrictMono (indices ∘ φ))
    (T₁ : PacketTargets C (D.plan R₀).working)
    (point : ∀ q, T₁.point q = T.point (indices (φ q)))
    (lift : ∀ q, T₁.lift q = T.lift (indices (φ q)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (lead : ℕ → ℝ) (hlead_top : Tendsto lead atTop atTop)
    (S : SelectedHistoryFamily D.pathSupply D.uniform_forward_anchors.rateConstant
      (D.plan R₀).working)
    (input : ∀ q, (S.family.test q).input (((S.family.test q).workingAnchor + lead q : ℝ) : ℂ) =
      fun j => (T₁.point (σ q) j : ℂ))
    (lifts : ∀ q, (S.evaluation q).lift true C.firstBand = T₁.lift (σ q))
    (slow : S.SlowStrips)
    (N : ℕ) (chain : ∀ q, FirstLeafIsolation D.pathSupply ν (S.history (q + N)))
    (T₀ : ControlledTerminalFamily D.pathSupply (packetLastBand C) (exponentCoordinates m ν)
      (exponentCoordinates m ν (packetLastBand C)) (packetLastBand_last C))
    (hselected : ∀ q, T₀.selected q = (chain q).node (packetLastBand C))
    (hisolated : ∀ q, HEq (T₀.isolated q) (chain q).terminal)
    (hanchor : ∀ q, T₀.anchor q = (S.family.test (q + N)).workingAnchor + lead (q + N))
    (hcompact : T₀.ordinaryCompact = K)
    (hsame : ∀ q, SamePacketPath (S.family.test (q + N)) (T₀.isolated q).next.test)
    (hlifts : ∀ q, ((T₀.isolated q).next.evaluation ()).lift = (S.evaluation (q + N)).lift)
    (hinner : ∀ q, ((T₀.anchor q : ℝ) : ℂ) ∈ coupledInterior
      (T₀.isolated q).next.test.geometry true C.firstBand (packetLastBand C))
    (hterminal : ∀ q, ((T₀.anchor q : ℝ) : ℂ) ∈ terminalCoupledDomain
      (T₀.isolated q).narrowing.geometry true (packetLastBand C)) :
    Nonempty (FirstLeafTargetWindow C D ν T indices) := by
  classical
  let W := (D.plan R₀).working
  let last := packetLastBand C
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
  · exact coefficientRoom htK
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

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
