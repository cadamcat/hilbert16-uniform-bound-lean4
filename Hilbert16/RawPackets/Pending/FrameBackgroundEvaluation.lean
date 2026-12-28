import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.ChartReevaluationExists
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.OneRateLayers

private theorem lifted_representative_transport {Tag : Type} {d : ℕ}
    {G H : LiftedFunction Tag d} (h : G = H) (ρ : H.Representative) :
    ∃ σ : G.Representative, G.tag σ = H.tag ρ ∧ G.domain σ = H.domain ρ ∧
      G.value σ = H.value ρ := by
  subst h
  exact ⟨ρ, rfl, rfl, rfl⟩

private theorem complexOrdinaryPart_input {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem isOpen_chartFramePreimage {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    IsOpen (chartFramePreimage T E.domain) := by
  have h : chartFramePreimage T E.domain = T.ordinary.domain ∩ T.ordinary.value ⁻¹' E.domain := rfl
  rw [h]
  exact T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage T.ordinary.domain_open E.domain_open

private theorem raw_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {hE : FlagChartRegular E} {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (core.backgroundAtlas l).raw sign α = flagFrameBackgroundRaw E hE l α := by
  rw [congrFun hframe l]
  rfl

private theorem raw_value_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {hE : FlagChartRegular E} {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (r : ((core.backgroundAtlas l).raw sign α).Representative) :
    ((core.backgroundAtlas l).raw sign α).value r =
      (flagFrameBackgroundRaw E hE l α).value none := by
  have h := raw_eq hframe l sign α
  revert r
  generalize hG : (core.backgroundAtlas l).raw sign α = G
  have : G = flagFrameBackgroundRaw E hE l α := hG ▸ h
  subst this
  intro r
  rfl

private theorem raw_domain_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {hE : FlagChartRegular E} {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (r : ((core.backgroundAtlas l).raw sign α).Representative) :
    ((core.backgroundAtlas l).raw sign α).domain r =
      {x | complexOrdinaryPart x ∈ E.domain} := by
  have h := raw_eq hframe l sign α
  revert r
  generalize hG : (core.backgroundAtlas l).raw sign α = G
  have : G = flagFrameBackgroundRaw E hE l α := hG ▸ h
  subst this
  intro r
  rfl

private theorem bg_value_eq {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
    {hE : FlagChartRegular E} {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    (sign : Bool) (j l : Fin m)
    (r : (core.background sign j l).Representative) :
    (core.background sign j l).value r =
      (flagFrameBackgroundRaw E hE l ⟨j.castSucc, 0⟩).value none := by
  have h : core.background sign j l = flagFrameBackgroundRaw E hE l ⟨j.castSucc, 0⟩ := by
    rw [core.background_raw_identity, raw_eq hframe]
  revert r
  generalize hG : core.background sign j l = G
  have : G = flagFrameBackgroundRaw E hE l ⟨j.castSucc, 0⟩ := hG ▸ h
  subst this
  intro r
  rfl

/- Port only the background/backgroundRaw part of exists_chartReevaluation.
The frame equality gives identity-tag global background formulas. Extend
backgroundRaw domains by the ordinary chart preimage and use the formula's
jets there, retaining the seed's main raws, logarithms, cutoffs and lifts.
The seed representation proves the background identities on its rooms.
Source: 04-calculus.tex:90–158; ChartReevaluationExists:56–132. -/
/-- A frame evaluation admits global chart background raws at the same lifts.
Source: `04-calculus.tex:90–158`. -/
theorem frameBackgroundEvaluation_exists {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (hE : FlagChartRegular E) {core : PacketCore (FlagLift F) F n b}
    (hframe : core.backgroundAtlas = flagFrameBackgroundAtlas E hE)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ chartFramePreimage T E.domain)
    (seed : PacketEvaluation core T) :
    ∃ evaluation : PacketEvaluation core T,
      evaluation.lift = seed.lift ∧ ChartFrameBackgroundEvaluation E hE evaluation := by
  let evaluation : PacketEvaluation core T := {
    domain := seed.domain
    domain_open := seed.domain_open
    raw := seed.raw
    coverageThreshold := seed.coverageThreshold
    coverage_ready := seed.coverage_ready
    requested_band := seed.requested_band
    lift := seed.lift
    root_lifts := seed.root_lifts
    raw_lift := seed.raw_lift
    background := fun sign j l => {
      lift := seed.lift sign j
      jet := fun word z => complexIndependentJet word
        ((flagFrameBackgroundRaw E hE l ⟨j.castSucc, 0⟩).value none) (T.input z)
      locally_represented := fun z hz => by
        obtain ⟨W, r, hW, hzW, htag, hrep'⟩ := (seed.background sign j l).locally_represented z hz
        refine ⟨W, r, hW, hzW, ?_, fun w hw => ⟨(hrep' w hw).1, fun word => ?_⟩⟩
        · rw [htag, seed.background_lift]
        · have hval' := bg_value_eq hframe sign j l r
          rw [hval']
    }
    logarithm := seed.logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := seed.logarithm_lift
    background_identity := fun sign j l z hz => by
      obtain ⟨W, r, hW, hzW, -, hrep'⟩ := (seed.background sign j l).locally_represented z hz
      have h := (hrep' z ⟨hzW, hz⟩).2 []
      change (seed.background sign j l).jet [] z =
        (core.background sign j l).value r (T.input z) at h
      have hval' := bg_value_eq hframe sign j l r
      show (flagFrameBackgroundRaw E hE l ⟨j.castSucc, 0⟩).value none (T.input z) =
        (T.geometry.determination sign j).background z l
      rw [← hval', ← h]
      exact seed.background_identity sign j l z hz
    logarithm_identity := seed.logarithm_identity
    backgroundRawDomain := fun l sign α =>
      chartFramePreimage T E.domain ∪ seed.backgroundRawDomain l sign α
    backgroundRawDomain_open := fun l sign α =>
      (isOpen_chartFramePreimage E T).union (seed.backgroundRawDomain_open l sign α)
    backgroundRaw := fun l sign α => {
      lift := (seed.backgroundRaw l sign α).lift
      jet := fun word z => complexIndependentJet word
        ((flagFrameBackgroundRaw E hE l α).value none) (T.input z)
      locally_represented := fun z hz => by
        rcases hz with hzU | hzSeed
        · obtain ⟨σ, htag, hdom, hfun⟩ :=
            lifted_representative_transport
              (raw_eq hframe l sign α) ((seed.backgroundRaw l sign α).lift)
          refine ⟨chartFramePreimage T E.domain, σ,
            isOpen_chartFramePreimage E T, hzU, ?_, fun w hw => ⟨?_, fun word => ?_⟩⟩
          · rw [htag]
            rfl
          · rw [hdom]
            show complexOrdinaryPart (T.input w) ∈ E.domain
            rw [complexOrdinaryPart_input]
            exact hw.1.2
          · rw [hfun]
            rfl
        · obtain ⟨W, r, hW, hzW, htag, hrep'⟩ :=
            (seed.backgroundRaw l sign α).locally_represented z hzSeed
          refine ⟨W, r, hW, hzW, htag, fun w hw => ⟨?_, fun word => ?_⟩⟩
          · rcases hw.2 with hwU | hwSeed
            · rw [raw_domain_eq hframe l sign α r]
              show complexOrdinaryPart (T.input w) ∈ E.domain
              rw [complexOrdinaryPart_input]
              exact hwU.2
            · exact (hrep' w ⟨hw.1, hwSeed⟩).1
          · have hval' := raw_value_eq hframe l sign α r
            rw [hval']
    }
    backgroundRaw_lift := fun l sign j α => seed.backgroundRaw_lift l sign j α
    terminalLift := seed.terminalLift
    raw_terminal_lift := seed.raw_terminal_lift
    backgroundRaw_terminal_lift := fun l sign ν => seed.backgroundRaw_terminal_lift l sign ν
    background_zero_prefix := fun l sign j =>
      (seed.background_zero_prefix l sign j).trans Set.subset_union_right
    background_zero_value := fun l sign j word z hz => rfl
    requested_domains := fun u hu => by
      dsimp only
      cases huNode : u.backgroundNode with
      | none =>
        have hseed := seed.requested_domains u hu
        dsimp only at hseed ⊢
        rw [huNode] at hseed
        exact hseed
      | some l =>
        have hseed := seed.requested_domains u hu
        dsimp only at hseed ⊢
        rw [huNode] at hseed
        exact fun valid => (hseed valid).trans Set.subset_union_right
    cutoffDomain := seed.cutoffDomain
    cutoff := seed.cutoff
  }
  refine ⟨evaluation, rfl, ⟨hroom, fun l sign α word z hz => rfl⟩⟩

end Hilbert16.RawPackets
