import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CoupledPacket
import Hilbert16.PackageProofs.TerminalIsolation.PieceSmooth
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.Pending.GlueSourcesAtOfParts
import Hilbert16.Separation.Pending.StateGlueLocal
import Hilbert16.Separation.Pending.StatePacket
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # The source of each term of a glued packet

Piece terms are multiplied by weights of modulus at most one. A
nonzero term comes from an active piece source at the same precision
and with the same cost. The seam sources are included unchanged.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

open private coupledPiece_jet_contDiffOn bandWeight norm_bandWeight_le_one bandWeight_stops_at_join
  bandWeight_on_closed_piece bandWeight_on_collar join_source_stops_at_join join_source_val_zero_of_ne
  join_source_val_zero_on_closed_piece weightedSource weightedSource_sourceWithin join_source_in_band from Hilbert16.Separation.Pending.GlueSourcesAtOfParts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

set_option maxHeartbeats 6000000 in
/-- The selected source list records its piece and seam origins. -/
theorem glueSourcesAt_of_parts_with_origins {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} (sign : Bool) {p : Fin m} {ell : Space m}
    (σ : StateSeams T H p)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (P : ∀ j (hj : j ≤ p), PieceSourcesAt E H sign j ((piece j hj).jet []))
    (Q : ∀ j (hj : j < p), SeamJoinSourceAt E sign σ ((piece j hj.le).jet [])
      ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
        (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet []) j hj)
    {N : ℕ} {c K : ℝ} (hcount : ∀ j hj, (P j hj).count ≤ N)
    (hP : ∀ j hj q, sourceWithin ((P j hj).source q) c K) (hQ : ∀ j hj, sourceWithin (Q j hj).source c K) :
    ∃ Src : GlueSources E sign p H (σ.glue sign (pieceJets piece)),
      Src.sourceCount ≤ m * N + m ∧ (∀ q, sourceWithin (Src.source q) c K) ∧
      ∀ q,
        (∃ h : Src.sourceBand q ≤ p, ∃ l : Fin (P (Src.sourceBand q) h).count,
          let original := (P (Src.sourceBand q) h).source l
          (Src.source q).mechanism = original.mechanism ∧ (Src.source q).cost = original.cost ∧
          (Src.source q).precision = original.precision ∧ (Src.source q).costLower = original.costLower ∧
          ∀ z, (Src.source q).value z ≠ 0 → original.value z ≠ 0) ∨
        ∃ (j : Fin m) (hj : j < p),
          HEq (Src.source q) (Q j hj).source ∧ (Src.source q).precision = (Q j hj).source.precision ∧
            (Src.source q).costLower = (Q j hj).source.costLower ∧
            (Src.source q).mechanism.joinIndex = some j := by
  let j_fin : Fin (p.val + 1) → Fin m := fun j => ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) p.isLt⟩
  have hj_fin : ∀ j : Fin (p.val + 1), j_fin j ≤ p := fun j => by change j.val ≤ p.val; omega
  let j_join_fin : Fin p.val → Fin m := fun j => ⟨j.val, lt_trans j.isLt p.isLt⟩
  have hj_join : ∀ j : Fin p.val, j_join_fin j < p := fun j => by change j.val < p.val; exact j.isLt
  let next_fin : Fin p.val → Fin m := fun j => ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (hj_join j)) p.isLt⟩
  have hnext_le : ∀ j : Fin p.val, next_fin j ≤ p := fun j => by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt (hj_join j)

  let Idx := (Σ j : Fin (p.val + 1), Fin (P (j_fin j) (hj_fin j)).count) ⊕ Fin p.val
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let srcBand : Idx → Fin m := fun x =>
    match x with
    | Sum.inl ⟨j, _⟩ => j_fin j
    | Sum.inr j => next_fin j
  have srcBand_le : ∀ x : Idx, srcBand x ≤ p := by
    intro x
    cases x with
    | inl j => exact hj_fin j.1
    | inr j => exact hnext_le j
  let srcOfIdx : ∀ x : Idx, PacketSource E sign (srcBand x) H := fun x =>
    match x with
    | Sum.inl ⟨j, q⟩ => weightedSource ((P (j_fin j) (hj_fin j)).source q)
        (bandWeight σ sign (j_fin j) (hj_fin j))
        (fun z hz => norm_bandWeight_le_one σ sign (j_fin j) (hj_fin j) hz)
    | Sum.inr j => (Q (j_join_fin j) (hj_join j)).source

  have h_in_band : ∀ q, Function.support (srcOfIdx (e q)).value ⊆
      (T.geometry.room sign (srcBand (e q))).domain := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro z hz
      have hnz : (srcOfIdx (Sum.inl ⟨j, q_piece⟩)).value z ≠ 0 := Function.mem_support.mp hz
      dsimp [srcOfIdx] at hnz
      have h_piece_nz : ((P (j_fin j) (hj_fin j)).source q_piece).value z ≠ 0 := by
        intro h0
        apply hnz
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hsupp := (P (j_fin j) (hj_fin j)).support q_piece (Function.mem_support.mpr h_piece_nz)
      dsimp [srcBand]
      exact hsupp
    · dsimp [srcOfIdx, srcBand]
      exact join_source_in_band σ piece Q (j_join_fin j_join) (hj_join j_join)

  have h_stops : ∀ q z, (srcOfIdx (e q)).value z ≠ 0 → srcBand (e q) < p →
      signedHeight sign z < (T.geometry.room sign (srcBand (e q))).good z.re +
        (T.geometry.room sign (srcBand (e q))).collarWidth z.re := by
    intro q z
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      have hnz_s : ((P (j_fin j) (hj_fin j)).source q_piece).value z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hz_dom := (P (j_fin j) (hj_fin j)).support q_piece (Function.mem_support.mpr hnz_s)
      have hs : (T.geometry.room sign (j_fin j)).start < z.re := by
        simpa only [T.geometry.common_start] using hz_dom.1
      have hnz_w : bandWeight σ sign (j_fin j) (hj_fin j) z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, zero_mul]
      exact bandWeight_stops_at_join σ sign (hj_fin j) hlt hs hnz_w
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      exact join_source_stops_at_join σ piece Q (j_join_fin j_join) (hj_join j_join) hlt hval

  have hcount_bound : Fintype.card Idx ≤ m * N + m := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum_le : (∑ j : Fin (p.val + 1), (P (j_fin j) (hj_fin j)).count) ≤ (p.val + 1) * N := by
      have h1 : (∑ j : Fin (p.val + 1), (P (j_fin j) (hj_fin j)).count) ≤ ∑ j : Fin (p.val + 1), N :=
        Finset.sum_le_sum (fun j _ => hcount (j_fin j) (hj_fin j))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hp_le : (p.val + 1) * N ≤ m * N := by
      have : p.val + 1 ≤ m := p.isLt
      nlinarith
    have hp_m : p.val ≤ m := le_of_lt p.isLt
    omega

  have h_within : ∀ q, sourceWithin (srcOfIdx (e q)) c K := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · dsimp [srcOfIdx]
      exact weightedSource_sourceWithin ((P (j_fin j) (hj_fin j)).source q_piece) _ _
        (hP (j_fin j) (hj_fin j) q_piece)
    · dsimp [srcOfIdx]
      exact hQ (j_join_fin j_join) (hj_join j_join)

  have h_exact : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ (σ.glue sign (pieceJets piece)) z Complex.I -
        Complex.I * fderiv ℝ (σ.glue sign (pieceJets piece)) z 1 =
      ∑ q, (srcOfIdx (e q)).value z := by
    intro z hz hwin
    change pathDefect (σ.glue sign (pieceJets piece)) z = ∑ q, (srcOfIdx (e q)).value z
    have h_sum_reindex : (∑ q, (srcOfIdx (e q)).value z) =
        (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) +
        ∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z := by
      have hsum1 : (∑ q, (srcOfIdx (e q)).value z) = ∑ x : Idx, (srcOfIdx x).value z :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum1, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [h_sum_reindex]
    rcases coupled_domain_closed_cover T.geometry sign p z hz with ⟨j₀, hj₀, hclosed⟩ | ⟨j₀, hj₀, hcollar⟩
    · have hjoin_zero : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp [srcOfIdx]
        exact join_source_val_zero_on_closed_piece σ piece Q hj₀ hclosed (j_join_fin j) (hj_join j)
      rw [hjoin_zero, add_zero]
      let j₀_idx : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀⟩
      have hpiece_sum : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ q : Fin (P (j_fin j₀_idx) (hj_fin j₀_idx)).count,
            ((P (j_fin j₀_idx) (hj_fin j₀_idx)).source q).value z := by
        have hsingle : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
            ∑ q : Fin (P (j_fin j₀_idx) (hj_fin j₀_idx)).count,
              (srcOfIdx (Sum.inl ⟨j₀_idx, q⟩)).value z := by
          refine Finset.sum_eq_single j₀_idx (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          dsimp [srcOfIdx, weightedSource]
          have hjne : j_fin j ≠ j₀ := by intro h; apply hne; ext; exact congr_arg (fun (x : Fin m) => x.val) h
          have hw0 := bandWeight_on_closed_piece σ sign hj₀ hclosed (j_fin j) (hj_fin j)
          rw [if_neg hjne] at hw0
          simp only [hw0, zero_mul, Finset.sum_const_zero]
        rw [hsingle]
        dsimp [srcOfIdx, weightedSource]
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        have hw1 := bandWeight_on_closed_piece σ sign hj₀ hclosed (j_fin j₀_idx) (hj_fin j₀_idx)
        rw [if_pos heq] at hw1
        simp only [hw1, one_mul]
      rw [hpiece_sum]
      have hz_adm : z ∈ T.admittedRegion H sign (j_fin j₀_idx) .band := by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact ⟨Hilbert16.PackageProofs.TerminalIsolation.coupledClosedInterior_belowSide
          T.geometry hj₀ hclosed hz, hwin⟩
      have hexact := (P (j_fin j₀_idx) (hj_fin j₀_idx)).exact z hz_adm
      rw [← hexact]
      have hloc := (σ.glue_local sign (pieceJets piece)).1 (j_fin j₀_idx) (hj_fin j₀_idx) z (by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact hclosed)
      rw [pathDefect_congr hloc]
      have hjet : pieceJets piece (j_fin j₀_idx) = (piece (j_fin j₀_idx) (hj_fin j₀_idx)).jet [] := by
        unfold pieceJets
        rw [dif_pos (hj_fin j₀_idx)]
      rw [hjet]
      rfl
    · let j₀_join : Fin p.val := ⟨j₀.val, hj₀⟩
      let j₀_piece : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀.le⟩
      let next_piece : Fin (p.val + 1) := ⟨j₀.val + 1, Nat.succ_lt_succ hj₀⟩
      let jA := j_fin j₀_piece
      let hjA := hj_fin j₀_piece
      let jB := j_fin next_piece
      let hjB := hj_fin next_piece
      let jJ := j_join_fin j₀_join
      let hjJ := hj_join j₀_join
      have heqA : jA = j₀ := by ext; rfl
      have heqB_val : jB.val = j₀.val + 1 := rfl
      have hjnext : j₀.val + 1 < m := by have := p.isLt; change j₀.val < p.val at hj₀; omega
      let next : Fin m := ⟨j₀.val + 1, hjnext⟩
      have heqB : jB = next := by ext; rfl
      obtain ⟨hzA', hzB'⟩ := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_mem_collar hdomain hj₀ hjnext hcollar hwin
      obtain ⟨hbA', hbB', _⟩ := Hilbert16.PackageProofs.TerminalIsolation.coupledCollar_belowSide_next T.geometry hjnext hcollar
      have haA : z ∈ T.admittedRegion H sign jA .band := by rw [heqA]; exact ⟨hbA', hwin⟩
      have haB : z ∈ T.admittedRegion H sign jB .band := by rw [heqB]; exact ⟨hbB', hwin⟩
      have hzA : z ∈ (T.geometry.room sign jA).domain ∩
          E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩ := by rw [heqA]; exact hzA'
      have hzB : z ∈ (T.geometry.room sign jB).domain ∩
          E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩ := by rw [heqB]; exact hzB'
      let χ := (σ.rule sign j₀ hj₀).value
      let a := (piece jA hjA).jet []
      let b := (piece jB hjB).jet []

      have hjoin_sum : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) =
          (Q jJ hjJ).source.value z := by
        refine Finset.sum_eq_single j₀_join (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        dsimp [srcOfIdx]
        have hjne : j_join_fin j ≠ j₀ := by
          intro h
          apply hne
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        exact join_source_val_zero_of_ne σ piece Q hj₀ (hj_join j) hjne hcollar
      rw [hjoin_sum]
      have hcollar' : z ∈ (T.geometry.room sign jJ).collar := by
        have : jJ = j₀ := by ext; rfl
        rwa [this]
      have hQ_val := (Q jJ hjJ).value_on_collar z hcollar' hwin
      have ha_val : ((piece jJ hjJ.le).jet []) z = a z := by
        have hj_eq : jJ = jA := by ext; rfl
        cases hj_eq
        rfl
      have hb_val : ((piece ⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩
          (by change jJ.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjJ)).jet []) z = b z := by
        have hj_eq : (⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩ : Fin m) = jB := by ext; rfl
        cases hj_eq
        rfl
      have hrule_eq : (σ.rule sign jJ hjJ).value = χ := by
        have : jJ = j₀ := by ext; rfl
        cases this
        rfl
      rw [ha_val, hb_val, hrule_eq] at hQ_val
      change (Q jJ hjJ).source.value z = (b z - a z) * pathDefect χ z at hQ_val
      rw [hQ_val]

      let S : Finset (Fin (p.val + 1)) := {j₀_piece, next_piece}
      have hne_pieces : j₀_piece ≠ next_piece := by
        intro h
        have := congr_arg Fin.val h
        dsimp [j₀_piece, next_piece] at this
        omega
      have hsum_S : (∑ j : Fin (p.val + 1), ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ j ∈ S, ∑ q : Fin (P (j_fin j) (hj_fin j)).count,
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z := by
        have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
        refine (Finset.sum_subset hS_sub (fun j _ hj_not_in_S => ?_)).symm
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not_in_S
        dsimp [srcOfIdx, weightedSource]
        have hne1 : j_fin j ≠ j₀ := by
          intro h
          apply hj_not_in_S.1
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        have hne2 : (j_fin j).val ≠ j₀.val + 1 := by
          intro h
          apply hj_not_in_S.2
          ext
          exact h
        have hw := bandWeight_on_collar σ sign hj₀ hcollar (j_fin j) (hj_fin j)
        rw [if_neg hne1, if_neg hne2] at hw
        simp only [hw, zero_mul, Finset.sum_const_zero]
      rw [hsum_S]
      have hnot_mem : j₀_piece ∉ ({next_piece} : Finset (Fin (p.val + 1))) := by
        simp only [Finset.mem_singleton]
        exact hne_pieces
      rw [Finset.sum_insert hnot_mem, Finset.sum_singleton]
      dsimp [srcOfIdx, weightedSource]
      have hwA := bandWeight_on_collar σ sign hj₀ hcollar jA hjA
      rw [if_pos heqA] at hwA
      have hwB := bandWeight_on_collar σ sign hj₀ hcollar jB hjB
      have hB_ne : jB ≠ j₀ := by intro h; have := congr_arg Fin.val h; omega
      rw [if_neg hB_ne, if_pos heqB_val] at hwB
      rw [hwA, hwB]
      have hP_A : (∑ q : Fin (P jA hjA).count, (1 - χ z) * ((P jA hjA).source q).value z) =
          (1 - χ z) * pathDefect a z := by
        rw [← Finset.mul_sum]
        rw [← (P jA hjA).exact z haA]
        rfl
      have hP_B : (∑ q : Fin (P jB hjB).count, χ z * ((P jB hjB).source q).value z) =
          χ z * pathDefect b z := by
        rw [← Finset.mul_sum]
        rw [← (P jB hjB).exact z haB]
        rfl
      rw [hP_A, hP_B]

      have ha_diff : DifferentiableAt ℝ a z := by
        have hopen : IsOpen ((T.geometry.room sign jA).domain ∩
            E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩) :=
          (Hilbert16.Separation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn E sign jA p ell (piece jA hjA)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzA)).differentiableAt (by simp)
      have hb_diff : DifferentiableAt ℝ b z := by
        have hopen : IsOpen ((T.geometry.room sign jB).domain ∩
            E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩) :=
          (Hilbert16.Separation.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := Hilbert16.PackageProofs.TerminalIsolation.coupledPiece_jet_contDiffOn E sign jB p ell (piece jB hjB)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzB)).differentiableAt (by simp)
      have hχ_diff : DifferentiableAt ℝ χ z := by
        have hopen := inner_collar_isOpen T.geometry sign j₀ hjnext
        exact ((σ.rule sign j₀ hj₀).smooth.contDiffAt (hopen.mem_nhds hcollar)).differentiableAt (by simp)

      have hloc := (σ.glue_local sign (pieceJets piece)).2.1 j₀ hj₀ z hcollar
      have hjetA : pieceJets piece j₀ = a := by
        have : j₀ = jA := by ext; rfl
        rw [this]
        unfold pieceJets
        rw [dif_pos hjA]
      have hjetB : pieceJets piece ⟨j₀.val + 1, by omega⟩ = b := by
        have : (⟨j₀.val + 1, by omega⟩ : Fin m) = jB := by ext; rfl
        rw [this]
        unfold pieceJets
        rw [dif_pos hjB]
      simp only [hjetA, hjetB] at hloc
      rw [pathDefect_congr hloc]
      rw [pathDefect_interpolation hχ_diff ha_diff hb_diff]

  let Src : GlueSources E sign p H (σ.glue sign (pieceJets piece)) := {
    sourceCount := Fintype.card Idx
    sourceBand := fun q => srcBand (e q)
    sourceBand_le := fun q => srcBand_le (e q)
    source := fun q => srcOfIdx (e q)
    source_in_band := h_in_band
    source_stops_at_join := h_stops
    exact_defect := h_exact
  }
  refine ⟨Src, hcount_bound, h_within, ?_⟩
  intro q
  change (∃ h : srcBand (e q) ≤ p, ∃ l : Fin (P (srcBand (e q)) h).count,
      let original := (P (srcBand (e q)) h).source l
      (srcOfIdx (e q)).mechanism = original.mechanism ∧ (srcOfIdx (e q)).cost = original.cost ∧
      (srcOfIdx (e q)).precision = original.precision ∧ (srcOfIdx (e q)).costLower = original.costLower ∧
      ∀ z, (srcOfIdx (e q)).value z ≠ 0 → original.value z ≠ 0) ∨
    ∃ (j : Fin m) (hj : j < p),
      HEq (srcOfIdx (e q)) (Q j hj).source ∧ (srcOfIdx (e q)).precision = (Q j hj).source.precision ∧
        (srcOfIdx (e q)).costLower = (Q j hj).source.costLower ∧
        (srcOfIdx (e q)).mechanism.joinIndex = some j
  rcases e q with ⟨j, l⟩ | j
  · exact Or.inl ⟨hj_fin j, l, rfl, rfl, rfl, rfl, fun _ active => (mul_ne_zero_iff.mp active).2⟩
  · refine Or.inr ⟨j_join_fin j, hj_join j, HEq.rfl, rfl, rfl, ?_⟩
    change (Q (j_join_fin j) (hj_join j)).source.mechanism.joinIndex = _
    rw [(Q (j_join_fin j) (hj_join j)).mechanism]
    rfl

#print axioms glueSourcesAt_of_parts_with_origins

end Hilbert16.CleanRoom
