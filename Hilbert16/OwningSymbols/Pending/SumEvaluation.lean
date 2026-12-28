import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.TailWindow
/-!
# Evaluations of sum tails

Source: 04-calculus.tex:93–109,245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section SumEvaluationHelpers

open scoped Topology

private theorem complexIndependentJet_add {d : ℕ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    {f g : ComplexSpace d → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ word : List (ComplexDerivativeSlot d), ∀ x ∈ U,
      complexIndependentJet word (fun z => f z + g z) x =
        complexIndependentJet word f x + complexIndependentJet word g x
  | [], _, _ => rfl
  | slot :: word, x, hx => by
    obtain ⟨j, imaginary⟩ := slot
    have hsmoothF := independentJet_smooth hU hf word
    have hsmoothG := independentJet_smooth hU hg word
    rw [complexIndependentJet, complexIndependentJet, complexIndependentJet]
    have heq : complexIndependentJet word (fun z => f z + g z) =ᶠ[𝓝 x]
        fun y => complexIndependentJet word f y + complexIndependentJet word g y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact complexIndependentJet_add hU hf hg word y hy
    change (fderiv ℝ (complexIndependentJet word (fun z => f z + g z)) x)
        (Pi.single j (if imaginary then Complex.I else 1)) =
      (fderiv ℝ (complexIndependentJet word f) x)
        (Pi.single j (if imaginary then Complex.I else 1)) +
        (fderiv ℝ (complexIndependentJet word g) x)
          (Pi.single j (if imaginary then Complex.I else 1))
    rw [heq.fderiv_eq, fderiv_fun_add
      ((hsmoothF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hsmoothG.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)), add_apply]

private def castRaw {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g' D input :=
  h ▸ E

private theorem castRaw_lift {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (castRaw h E).lift = E.lift := by
  cases h
  rfl

private theorem castRaw_jet {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (castRaw h E).jet word z = E.jet word z := by
  cases h
  rfl

private def sumLiftedEval {d : ℕ} {F G : LiftedFunction Tag d} {DF DG : Set ℂ}
    {input : ℂ → ComplexSpace d} (EF : LiftedEvaluation F DF input)
    (EG : LiftedEvaluation G DG input) (hL : EF.lift = EG.lift) :
    LiftedEvaluation (liftedAdd F G) (DF ∩ DG) input :=
  evaluationOfLocalCoverage (liftedAdd F G) (DF ∩ DG) input EF.lift (by
    intro z hz
    obtain ⟨hzF, hzG⟩ := (Set.mem_inter_iff _ _ _).mp hz
    obtain ⟨WF, rF, hWoF, hzWF, htagF, hrepF⟩ := EF.locally_represented z hzF
    obtain ⟨WG, rG, hWoG, hzWG, htagG, hrepG⟩ := EG.locally_represented z hzG
    refine ⟨WF ∩ WG, ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩,
      hWoF.inter hWoG, ⟨hzWF, hzWG⟩, rfl, ?_⟩
    intro w hw
    obtain ⟨hwW, hwD⟩ := (Set.mem_inter_iff _ _ _).mp hw
    obtain ⟨hwWF, hwWG⟩ := (Set.mem_inter_iff _ _ _).mp hwW
    obtain ⟨hwDF, hwDG⟩ := (Set.mem_inter_iff _ _ _).mp hwD
    exact ⟨(hrepF w ⟨hwWF, hwDF⟩).1, (hrepG w ⟨hwWG, hwDG⟩).1⟩)

private theorem sumLiftedEval_lift {d : ℕ} {F G : LiftedFunction Tag d} {DF DG : Set ℂ}
    {input : ℂ → ComplexSpace d} (EF : LiftedEvaluation F DF input)
    (EG : LiftedEvaluation G DG input) (hL : EF.lift = EG.lift) :
    (sumLiftedEval EF EG hL).lift = EF.lift := rfl

private theorem sumLiftedEval_jet {d : ℕ} {F G : LiftedFunction Tag d} {DF DG : Set ℂ}
    {input : ℂ → ComplexSpace d} (EF : LiftedEvaluation F DF input)
    (EG : LiftedEvaluation G DG input) (hL : EF.lift = EG.lift)
    (word : List (ComplexDerivativeSlot d)) {z : ℂ} (hz : z ∈ DF ∩ DG) :
    (sumLiftedEval EF EG hL).jet word z = EF.jet word z + EG.jet word z := by
  obtain ⟨hzF, hzG⟩ := (Set.mem_inter_iff _ _ _).mp hz
  obtain ⟨WF, rF, hWoF, hzWF, htagF, hrepF⟩ := EF.locally_represented z hzF
  obtain ⟨WG, rG, hWoG, hzWG, htagG, hrepG⟩ := EG.locally_represented z hzG
  have hFmem : input z ∈ F.domain rF := (hrepF z ⟨hzWF, hzF⟩).1
  have hGmem : input z ∈ G.domain rG := (hrepG z ⟨hzWG, hzG⟩).1
  let rep : (liftedAdd F G).Representative :=
    ⟨EF.lift, rF, rG, htagF, htagG.trans hL.symm⟩
  have hmem : input z ∈ (liftedAdd F G).domain rep := ⟨hFmem, hGmem⟩
  have hjet := evaluation_jet_at_representative (sumLiftedEval EF EG hL) hz
    (⟨rep, hmem, rfl⟩ : RepresentativeAt (liftedAdd F G) (sumLiftedEval EF EG hL).lift (input z))
    word
  rw [hjet]
  have hadd := complexIndependentJet_add
    ((F.domain_open rF).inter (G.domain_open rG))
    ((F.smooth rF).mono Set.inter_subset_left)
    ((G.smooth rG).mono Set.inter_subset_right)
    word (input z) ⟨hFmem, hGmem⟩
  simpa [rep, liftedAdd, (hrepF z ⟨hzWF, hzF⟩).2 word, (hrepG z ⟨hzWG, hzG⟩).2 word] using hadd

/-- The two summand evaluations share one lift at every label: at castSucc
labels it is the evaluation's band lift (`TailEvalOn.lift`), at terminal labels
it is the evaluation's terminal determination (`TailEvalOn.terminal_lift`). -/
private theorem summandLift_agree {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    {T₁ : PacketTailCore C D p π g} {T₂ : PacketTailCore C D p π h}
    {R : PacketRequest m n k b} {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas E)
    (L₂ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas E)
    (sign : Bool) (α : PacketLabel m) :
    (L₁.raw sign α).lift = (L₂.raw sign α).lift := by
  obtain ⟨j, ν⟩ := α
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · exact (L₁.lift sign j' ν).trans (L₂.lift sign j' ν).symm
  · exact (L₁.terminal_lift sign ν).trans (L₂.terminal_lift sign ν).symm

/-- Summand evaluations with one common lift at every label give an evaluation of the sum.
At labels `⟨j.castSucc, _⟩` the common lift is `E.lift sign j`, at a leaf
`⟨Fin.last m, _⟩` it is `E.terminalLift sign` (`summandLift_agree`). -/
private theorem sumEvaluation_of_commonLift {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas E)
    (L₂ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas E)
    (hLift : ∀ sign α, (L₁.raw sign α).lift = (L₂.raw sign α).lift) :
    ∃ L : TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) E,
      SumEvalSpec L₁ L₂ L ∧ ∀ sign α word z, z ∉ L.domain sign α → (L.raw sign α).jet word z = 0 := by
  classical
  let S₁ := tailRequested p π (summandRequest T₁.atlas T₂.atlas R)
  have hlabels : (tailRequested p π R).labels ⊆ S₁.labels := by
    intro x hx
    simp only [tailRequested] at hx ⊢
    rcases Finset.mem_union.mp hx with hR | hroot
    · exact Finset.mem_union_left _ hR
    · exact Finset.mem_union_right _ hroot
  have huses : ∀ u ∈ (tailRequested p π R).domainUses, u ∈ S₁.domainUses := by
    intro u hu
    have huR : u ∈ R.domainUses := by simpa [tailRequested] using hu
    have huS : u ∈ (summandRequest T₁.atlas T₂.atlas R).domainUses :=
      List.mem_append_left _ huR
    simpa [S₁, tailRequested] using huS
  let dom : Bool → PacketLabel m → Set ℂ := fun sign α => L₁.domain sign α ∩ L₂.domain sign α
  let rawEval : ∀ sign α,
      LiftedEvaluation ((sumAtlas T₁.atlas T₂.atlas).raw sign α) (dom sign α) T.input :=
    fun sign α => castRaw ((sumAtlas_spec T₁.atlas T₂.atlas).2 sign α).symm
      (sumLiftedEval (L₁.raw sign α) (L₂.raw sign α) (hLift sign α))
  obtain ⟨H, late, pay⟩ := exists_path_threshold_of_eventually T.path
    (L₁.coverage_ready.and L₂.coverage_ready)
  refine ⟨{
    room := ⟨L₁.room.ordinary, L₁.room.path, L₁.room.angles⟩
    coverageThreshold := H
    coverage_ready := late
    domain := dom
    domain_open := fun sign α => (L₁.domain_open sign α).inter (L₂.domain_open sign α)
    raw := rawEval
    lift := ?_
    terminal_lift := ?_
    requested := ?_
    domain_uses := ?_
  }, ?_, ?_⟩
  · intro sign j α
    rw [castRaw_lift, sumLiftedEval_lift]
    exact L₁.lift sign j α
  · intro sign ν
    rw [castRaw_lift, sumLiftedEval_lift]
    exact L₁.terminal_lift sign ν
  · intro sign j α hmem z hz
    exact ⟨L₁.requested sign j α (hlabels hmem) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩,
      L₂.requested sign j α (hlabels hmem) ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩⟩
  · intro u hu hnone hguard z hz
    exact ⟨L₁.domain_uses u (huses u hu) hnone hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).1⟩,
      L₂.domain_uses u (huses u hu) hnone hguard ⟨hz.1, hz.2.1, (pay z.re hz.2.2).2⟩⟩
  · refine ⟨fun sign α => rfl, fun sign α word z hz => ?_⟩
    rw [castRaw_jet]
    exact sumLiftedEval_jet (L₁.raw sign α) (L₂.raw sign α) (hLift sign α) word hz
  · intro sign α word z hout
    change (rawEval sign α).jet word z = 0
    unfold rawEval
    rw [castRaw_jet]
    dsimp only [sumLiftedEval, evaluationOfLocalCoverage]
    exact dite_eq_right hout

end SumEvaluationHelpers

/- Proof sketch. Domain `L₁.domain sign α ∩ L₂.domain sign α`; raw
`liftedAdd_liftedEvaluation` of the two summand evaluations (common lift `E.lift sign j`, from
`L₁.lift`, `L₂.lift`), transported along `(sumAtlas_spec _ _).2 sign α`; `lift` from `L₁.lift`.
`requested`: a requested label of `R` is a label of the summand request (`summandRequest`,
`Finset.mem_union_left`), as are both roots; so both evaluations cover the room. `domain_uses`:
the uses of `R` are uses of the summand request (`List.mem_append_left`). The spec holds by
construction (jets of `liftedAdd_liftedEvaluation` are sums). -/
/-- Summand evaluations give an evaluation of the sum tail on its requested part.
Source: 04-calculus.tex:93–109,245–268. -/
theorem sumEvaluation_with_zero {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas E)
    (L₂ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas E) :
    ∃ L : TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) E,
      SumEvalSpec L₁ L₂ L ∧ ∀ sign α word z, z ∉ L.domain sign α → (L.raw sign α).jet word z = 0 := by
  exact sumEvaluation_of_commonLift T₁ T₂ R L₁ L₂ (summandLift_agree L₁ L₂)

/-- The retained values on the intersection give the same sum independently
of the total extension. Source: 04-calculus.tex:93–109,245–268. -/
theorem sumEvaluation_exists {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {T : PacketTest F n b W}
    {E : PacketEvaluation C T}
    (L₁ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas E)
    (L₂ : TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas E) :
    ∃ L : TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) E, SumEvalSpec L₁ L₂ L := by
  obtain ⟨L, hs, _⟩ := sumEvaluation_with_zero T₁ T₂ R L₁ L₂
  exact ⟨L, hs⟩

end Hilbert16.OwningSymbols
