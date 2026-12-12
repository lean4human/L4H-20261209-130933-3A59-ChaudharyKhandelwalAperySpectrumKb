-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
-- Trureturing SHA be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import Mathlib

/-!
Apéry spectrum of {0, a, b, kb} at modulus kb

This file proves `wishpool_target_prop` from the frozen target for
L4H-20261209-130933-3A59-ChaudharyKhandelwalAperySpectrumKb.
Target SHA-256 7f58433d72df7dea12f05e6a9494287a08c1651e91a78565a556159c5cbe2dfb
https://github.com/lean4human/L4H-20261209-130933-3A59-ChaudharyKhandelwalAperySpectrumKb/blob/644fa635821bb8d4a8fc41f30f4d74c313cab2ea/lean/targets/proposition/Target.lean

Prashant Chaudhary and Kapil Khandelwal, *Undershoot of h-fold sumsets: Apéry
spectra, similar ordering and the three-distance theorem*, arXiv:2611.33046v1,
§8(2), printed and PDF p. 21.

> Other families. The spectrum of {0, a, b, 2b} is governed by the three-distance
> theorem (Section 5). Compute the spectrum at the modulus d of other complete-
> intersection families, such as {0, a, b, kb} with 0 < a < b coprime and k ≥ 3; for
> k ≥ 3, b is not a modulus, since b ∉ S₂.

https://arxiv.org/pdf/2611.33046v1 (p. 21)

The question here is the computation for the entire named family at d = kb.
The paper defines the interval count and semigroups in §2, pp. 5–6, the hole
sets in §3.1, Lemma 3.1 and Eq. (1), pp. 7–8, and the complete spectrum in
§3.2, p. 8. The k = 2 result in §5, Theorem 5.4, p. 16 uses modulus b.

The pinned `CKApery.family_spectrum` computes the descending spectrum with
multiplicities and zero padding. The supporting `CKApery.Params.residue_witness`
identifies the Apéry minima in the actual generated closures.
https://github.com/the-omega-institute/trureturing/blob/be8eb694f6dca314c6079d297ed6aa45725b698a/D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.lean (lines 894–906)
https://github.com/the-omega-institute/trureturing/blob/be8eb694f6dca314c6079d297ed6aa45725b698a/D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.lean (lines 235–248)
https://github.com/the-omega-institute/trureturing/blob/be8eb694f6dca314c6079d297ed6aa45725b698a/Blueprint/D5/S3/Arith/NumericalSemigroups/ChaudharyKhandelwalAperySpectrum.md (lines 189–203)
https://github.com/the-omega-institute/trureturing/blob/be8eb694f6dca314c6079d297ed6aa45725b698a/Problems/chaudhary-khandelwal-2026-apery-spectrum-kb.md (lines 13–41)

We include the pinned proof through `residue_witness` so that this file needs
only the frozen Target and Mathlib. The bridge below uses the minima to turn
the target's tests into semigroup membership. At a matched rectangle point
the two representatives sum to (x + y)d with x + y ≤ b + k − 2, giving both
vanishing bounds. Applying membership equivalence inside the interval counts
gives the target's list equality. Reading the list with default zero at index
n gives the paper's entry λ_(n+1).
-/

/-!
Apéry spectra for four-element sets of the form {0, a, b, kb}

The source spectrum uses Apéry minima and interval counts as in Chaudhary–Khandelwal,
arXiv:2611.33046v1, §§3.1–3.2. The computation at modulus kb answers the named
family in §8(2).
-/

structure CKApery.Params where
  a : ℕ
  b : ℕ
  k : ℕ
  a_pos : 0 < a
  a_lt_b : a < b
  coprime : Nat.Coprime a b
  k_ge : 3 ≤ k

def CKApery.Params.d (P : CKApery.Params) : ℕ := P.k * P.b

private theorem CKApery.Params.b_pos (P : CKApery.Params) : 0 < P.b := P.a_pos.trans P.a_lt_b

private theorem CKApery.Params.b_le_d (P : CKApery.Params) : P.b ≤ P.d := by
  unfold CKApery.Params.d
  have hk : 1 ≤ P.k := by have := P.k_ge; omega
  simpa using Nat.mul_le_mul_right P.b hk

private theorem CKApery.Params.d_pos (P : CKApery.Params) : 0 < P.d := P.b_pos.trans_le P.b_le_d

abbrev CKApery.Params.Rect (P : CKApery.Params) := Fin P.b × Fin P.k

def CKApery.Params.L (P : CKApery.Params) (x y : ℕ) : ℕ := P.a * x + P.b * y

def CKApery.Params.W (P : CKApery.Params) (x y : ℕ) : ℕ := (P.d - P.a) * x + (P.d - P.b) * y

private theorem CKApery.Params.L_add_W (P : CKApery.Params) (x y : ℕ) : P.L x y + P.W x y = P.d * (x + y) := by
  have ha := (P.a_lt_b.le).trans P.b_le_d
  have hb := P.b_le_d
  unfold CKApery.Params.L CKApery.Params.W
  zify [ha, hb]
  ring

/-- The two natural carries for a nonnegative coefficient pair. -/
private theorem CKApery.Params.two_carries (P : CKApery.Params) (p z : ℕ) :
    ∃ (q : P.Rect) (m n : ℕ),
      p = (q.1 : ℕ) + P.b * m ∧
      z + P.a * m = (q.2 : ℕ) + P.k * n ∧
      P.L p z = P.L q.1 q.2 + n * P.d ∧
      P.W p z = P.W q.1 q.2 + ((P.b - P.a) * m + (P.k - 1) * n) * P.d := by
  let m := p / P.b
  let x : Fin P.b := ⟨p % P.b, Nat.mod_lt _ P.b_pos⟩
  let n := (z + P.a * m) / P.k
  let y : Fin P.k := ⟨(z + P.a * m) % P.k, Nat.mod_lt _ (by have := P.k_ge; omega)⟩
  have hpx : p = (x : ℕ) + P.b * m := (Nat.mod_add_div p P.b).symm
  have hzy : z + P.a * m = (y : ℕ) + P.k * n :=
    (Nat.mod_add_div (z + P.a * m) P.k).symm
  have hL : P.L p z = P.L x y + n * P.d := by
    unfold CKApery.Params.L CKApery.Params.d
    calc
      P.a * p + P.b * z = P.a * x + P.b * (z + P.a * m) := by rw [hpx]; ring
      _ = _ := by rw [hzy]; ring
  have hW : P.W p z = P.W x y + ((P.b - P.a) * m + (P.k - 1) * n) * P.d := by
    have hab := P.a_lt_b.le
    have hb := P.b_le_d
    have ha := hab.trans hb
    have hk : 1 ≤ P.k := by have := P.k_ge; omega
    unfold CKApery.Params.W
    zify [ha, hb, hab, hk] at hpx hzy ⊢
    simp only [CKApery.Params.d, Nat.cast_mul]
    linear_combination ((P.k : ℤ) * P.b - P.a) * hpx + ((P.k : ℤ) * P.b - P.b) * hzy
  exact ⟨(x,y), m, n, hpx, hzy, hL, hW⟩

private def CKApery.Params.leftRes (P : CKApery.Params) (q : P.Rect) : Fin P.d := ⟨P.L q.1 q.2 % P.d, Nat.mod_lt _ P.d_pos⟩

def CKApery.Params.rightRes (P : CKApery.Params) (q : P.Rect) : Fin P.d := ⟨P.W q.1 q.2 % P.d, Nat.mod_lt _ P.d_pos⟩

private theorem CKApery.Params.leftRes_injective (P : CKApery.Params) : Function.Injective P.leftRes := by
  intro q q' h
  have hL : P.L q.1 q.2 ≡ P.L q'.1 q'.2 [MOD P.d] :=
    congrArg Fin.val h
  have hb : P.b ∣ P.d := ⟨P.k, Nat.mul_comm _ _⟩
  have hmodb := hL.of_dvd hb
  have hbY : P.b * (q.2 : ℕ) ≡ P.b * (q'.2 : ℕ) [MOD P.b] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  have hx : (q.1 : ℕ) = (q'.1 : ℕ) :=
    (Nat.ModEq.cancel_left_of_coprime P.coprime.symm
      (hbY.add_right_cancel hmodb)).eq_of_lt_of_lt q.1.isLt q'.1.isLt
  have hy : (q.2 : ℕ) = (q'.2 : ℕ) := by
    unfold CKApery.Params.L at hL
    rw [hx] at hL
    have hY := Nat.ModEq.add_left_cancel' _ hL
    have hY' : (q.2 : ℕ) * P.b ≡ (q'.2 : ℕ) * P.b [MOD P.k * P.b] := by
      simpa only [CKApery.Params.d, Nat.mul_comm P.b] using hY
    exact (Nat.ModEq.mul_right_cancel' P.b_pos.ne' hY').eq_of_lt_of_lt q.2.isLt q'.2.isLt
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)

private theorem CKApery.Params.residue_sum (P : CKApery.Params) (q : P.Rect) : P.L q.1 q.2 + P.W q.1 q.2 ≡ 0 [MOD P.d] := by
  rw [P.L_add_W]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

private theorem CKApery.Params.leftRes_bijective (P : CKApery.Params) : Function.Bijective P.leftRes := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨P.leftRes_injective, by simp [CKApery.Params.d, Nat.mul_comm]⟩

private theorem CKApery.Params.rightRes_bijective (P : CKApery.Params) : Function.Bijective P.rightRes := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [CKApery.Params.d, Nat.mul_comm]⟩
  intro q q' h
  apply P.leftRes_injective
  apply Fin.ext
  exact Nat.ModEq.add_right_cancel (congrArg Fin.val h)
    ((P.residue_sum q).trans (P.residue_sum q').symm)

/-- Coefficient membership for the two three-generator additive monoids. -/
private def CKApery.Params.Left (P : CKApery.Params) (t : ℕ) : Prop := ∃ p z c : ℕ, t = P.L p z + c * P.d

private def CKApery.Params.Right (P : CKApery.Params) (t : ℕ) : Prop := ∃ p z c : ℕ, t = P.W p z + c * P.d

private theorem CKApery.Params.generated_three_iff (g h d t : ℕ) :
    t ∈ AddSubmonoid.closure ({g, h, d} : Set ℕ) ↔
      ∃ p z c : ℕ, t = g * p + h * z + c * d := by
  constructor
  · intro ht
    induction ht using AddSubmonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, z, c, rfl⟩ := hx
      obtain ⟨p', z', c', rfl⟩ := hy
      exact ⟨p + p', z + z', c + c', by ring⟩
  · rintro ⟨p, z, c, rfl⟩
    let S := AddSubmonoid.closure ({g, h, d} : Set ℕ)
    have hg : g ∈ S := AddSubmonoid.subset_closure (by simp)
    have hh : h ∈ S := AddSubmonoid.subset_closure (by simp)
    have hd : d ∈ S := AddSubmonoid.subset_closure (by simp)
    simpa only [Nat.nsmul_eq_mul, Nat.mul_comm p g, Nat.mul_comm z h] using
      S.add_mem (S.add_mem (S.nsmul_mem hg p) (S.nsmul_mem hh z)) (S.nsmul_mem hd c)

private theorem CKApery.Params.left_eq_closure (P : CKApery.Params) (t : ℕ) :
    P.Left t ↔ t ∈ AddSubmonoid.closure ({P.a, P.b, P.d} : Set ℕ) :=
  (CKApery.Params.generated_three_iff P.a P.b P.d t).symm

private theorem CKApery.Params.right_eq_closure (P : CKApery.Params) (t : ℕ) :
    P.Right t ↔ t ∈ AddSubmonoid.closure ({P.d - P.a, P.d - P.b, P.d} : Set ℕ) :=
  (CKApery.Params.generated_three_iff (P.d - P.a) (P.d - P.b) P.d t).symm

private theorem CKApery.Params.left_progression (P : CKApery.Params) (q : P.Rect) (t : ℕ)
    (hr : t % P.d = P.leftRes q) :
    P.Left t ↔ ∃ c : ℕ, t = P.L q.1 q.2 + c * P.d := by
  constructor
  · rintro ⟨p, z, c, ht⟩
    obtain ⟨r, m, n, _, _, hL, _⟩ := P.two_carries p z
    have hform : t = P.L r.1 r.2 + (n + c) * P.d := by rw [ht, hL, Nat.add_mul, Nat.add_assoc]
    have hrq : r = q := by
      apply P.leftRes_injective
      apply Fin.ext
      rw [← hr, hform, Nat.add_mul_mod_self_right]
      rfl
    exact ⟨n + c, hrq ▸ hform⟩
  · rintro ⟨c, ht⟩
    exact ⟨q.1, q.2, c, ht⟩

private theorem CKApery.Params.right_progression (P : CKApery.Params) (q : P.Rect) (t : ℕ)
    (hr : t % P.d = P.rightRes q) :
    P.Right t ↔ ∃ c : ℕ, t = P.W q.1 q.2 + c * P.d := by
  constructor
  · rintro ⟨p, z, c, ht⟩
    obtain ⟨r, m, n, _, _, _, hW⟩ := P.two_carries p z
    let carry := (P.b - P.a) * m + (P.k - 1) * n
    have hform : t = P.W r.1 r.2 + (carry + c) * P.d := by
      rw [ht, hW]
      change P.W r.1 r.2 + carry * P.d + c * P.d = _
      exact (Nat.add_assoc _ _ _).trans
        (congrArg (fun t : ℕ => P.W r.1 r.2 + t) (Nat.add_mul carry c P.d).symm)
    have hrq : r = q := by
      apply P.rightRes_bijective.injective
      apply Fin.ext
      rw [← hr, hform, Nat.add_mul_mod_self_right]
      rfl
    exact ⟨carry + c, hrq ▸ hform⟩
  · rintro ⟨c, ht⟩
    exact ⟨q.1, q.2, c, ht⟩

private theorem CKApery.Params.left_minimum (P : CKApery.Params) (q : P.Rect) :
    IsLeast {t : ℕ | P.Left t ∧ t % P.d = P.leftRes q} (P.L q.1 q.2) := by
  constructor
  · exact ⟨⟨q.1, q.2, 0, by simp⟩, rfl⟩
  · intro t ht
    obtain ⟨c, rfl⟩ := (P.left_progression q t ht.2).mp ht.1
    exact Nat.le_add_right _ _

private theorem CKApery.Params.right_minimum (P : CKApery.Params) (q : P.Rect) :
    IsLeast {t : ℕ | P.Right t ∧ t % P.d = P.rightRes q} (P.W q.1 q.2) := by
  constructor
  · exact ⟨⟨q.1, q.2, 0, by simp⟩, rfl⟩
  · intro t ht
    obtain ⟨c, rfl⟩ := (P.right_progression q t ht.2).mp ht.1
    exact Nat.le_add_right _ _

/-- The opposite residue in the same modulus. -/
def CKApery.Params.negRes (P : CKApery.Params) (s : Fin P.d) : Fin P.d :=
  ⟨(P.d - s) % P.d, Nat.mod_lt _ P.d_pos⟩

private theorem CKApery.Params.leftRes_eq_neg (P : CKApery.Params) (q : P.Rect) : P.leftRes q = P.negRes (P.rightRes q) := by
  let s := P.rightRes q
  have h₁ : P.L q.1 q.2 + (s : ℕ) ≡ 0 [MOD P.d] :=
    ((Nat.mod_modEq _ _).add_left _).trans (P.residue_sum q)
  have h₂ : P.d - (s : ℕ) + (s : ℕ) ≡ 0 [MOD P.d] := by
    rw [Nat.sub_add_cancel s.isLt.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  apply Fin.ext
  exact Nat.ModEq.add_right_cancel' (s : ℕ) (h₁.trans h₂.symm)

/-- Each residue has a unique rectangle witness that computes both Apéry minima. -/
theorem CKApery.Params.residue_witness (P : CKApery.Params) (s : Fin P.d) :
    ∃! q : P.Rect, P.rightRes q = s ∧
      IsLeast {t : ℕ | t ∈ AddSubmonoid.closure ({P.a, P.b, P.d} : Set ℕ) ∧
        t % P.d = P.negRes s} (P.L q.1 q.2) ∧
      IsLeast {t : ℕ | t ∈ AddSubmonoid.closure ({P.d - P.a, P.d - P.b, P.d} : Set ℕ) ∧
        t % P.d = s} (P.W q.1 q.2) := by
  obtain ⟨q, rfl⟩ := P.rightRes_bijective.surjective s
  refine ⟨q, ⟨rfl, ?_, ?_⟩, ?_⟩
  · rw [← P.leftRes_eq_neg]
    simpa only [← P.left_eq_closure] using P.left_minimum q
  · simpa only [← P.right_eq_closure] using P.right_minimum q
  · intro r hr
    exact P.rightRes_bijective.injective hr.1

/-!
The following bridge continues the retained implementation for this exact
target. Its threshold-independent membership test applies to each position
of either source block.
-/

open ChaudharyKhandelwalKb

private theorem kb_add_multiple (p q d w n : ℕ)
    (hw : w ∈ generated p q d) (hres : w % d = n % d) (hle : w ≤ n) :
    n ∈ generated p q d := by
  have hquot : w / d ≤ n / d := Nat.div_le_div_right hle
  have hsplit : n / d = w / d + (n / d - w / d) := by omega
  have hn := Nat.div_add_mod n d
  have hw' := Nat.div_add_mod w d
  rw [hsplit, Nat.mul_add, ← hres, Nat.mul_comm d (n / d - w / d)] at hn
  have heq : n = w + (n / d - w / d) * d := by omega
  have hd : d ∈ generated p q d := AddSubmonoid.subset_closure (by simp)
  have hmultiple : (n / d - w / d) * d ∈ generated p q d := by
    simpa only [Nat.nsmul_eq_mul] using (generated p q d).nsmul_mem hd (n / d - w / d)
  rw [heq]
  exact (generated p q d).add_mem hw hmultiple

private theorem kb_test_of_minimum {b k p q n x y : ℕ} (hx : x < b) (hy : y < k)
    (hmin : IsLeast {t : ℕ | t ∈ generated p q (k * b) ∧ t % (k * b) = n % (k * b)}
      (p * x + q * y)) :
    hasRepresentative b k p q n = true ↔ n ∈ generated p q (k * b) := by
  simp only [hasRepresentative, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨u, _, v, _, hres, hle⟩
    let S := generated p q (k * b)
    have hp : p ∈ S := AddSubmonoid.subset_closure (by simp)
    have hq : q ∈ S := AddSubmonoid.subset_closure (by simp)
    have hw : p * u + q * v ∈ S := by
      simpa only [Nat.nsmul_eq_mul, Nat.mul_comm u p, Nat.mul_comm v q] using
        S.add_mem (S.nsmul_mem hp u) (S.nsmul_mem hq v)
    exact kb_add_multiple p q (k * b) _ n hw hres hle
  · intro hn
    exact ⟨x, hx, y, hy, hmin.1.2, hmin.2 (show n ∈
      {t : ℕ | t ∈ generated p q (k * b) ∧ t % (k * b) = n % (k * b)} from ⟨hn, rfl⟩)⟩

private theorem kb_negRes_involutive (P : CKApery.Params) (r : Fin P.d) :
    P.negRes (P.negRes r) = r := by
  apply Fin.ext
  change (P.d - ((P.d - (r : ℕ)) % P.d)) % P.d = (r : ℕ)
  by_cases hr : (r : ℕ) = 0
  · simp [hr]
  · have hr' := r.isLt
    rw [Nat.mod_eq_of_lt (show P.d - (r : ℕ) < P.d by omega)]
    rw [show P.d - (P.d - (r : ℕ)) = (r : ℕ) by omega, Nat.mod_eq_of_lt r.isLt]

private theorem kb_left_test (P : CKApery.Params) (hd : 0 < P.d) (n : ℕ) :
    hasRepresentative P.b P.k P.a P.b n = true ↔ n ∈ generated P.a P.b P.d := by
  let r : Fin P.d := ⟨n % P.d, Nat.mod_lt _ hd⟩
  obtain ⟨q, ⟨_, hmin, _⟩, _⟩ := P.residue_witness (P.negRes r)
  rw [kb_negRes_involutive P r] at hmin
  exact kb_test_of_minimum q.1.isLt q.2.isLt hmin

private theorem kb_right_test (P : CKApery.Params) (hd : 0 < P.d) (n : ℕ) :
    hasRepresentative P.b P.k (P.d - P.a) (P.d - P.b) n = true ↔
      n ∈ generated (P.d - P.a) (P.d - P.b) P.d := by
  let r : Fin P.d := ⟨n % P.d, Nat.mod_lt _ hd⟩
  obtain ⟨q, ⟨_, _, hmin⟩, _⟩ := P.residue_witness r
  exact kb_test_of_minimum q.1.isLt q.2.isLt hmin

private theorem kb_pair_bound (P : CKApery.Params) (hb : P.b ≤ P.d) (q : P.Rect) :
    P.L q.1 q.2 + P.W q.1 q.2 ≤ (P.b + P.k - 2) * P.d := by
  have ha := P.a_lt_b.le.trans hb
  have heq : P.L q.1 q.2 + P.W q.1 q.2 = ((q.1 : ℕ) + (q.2 : ℕ)) * P.d := by
    unfold CKApery.Params.L CKApery.Params.W
    zify [ha, hb]
    ring
  rw [heq]
  apply Nat.mul_le_mul_right
  have hx := q.1.isLt
  have hy := q.2.isLt
  omega

private theorem kb_left_tail (P : CKApery.Params) (hb : P.b ≤ P.d)
    {i s : ℕ} (hi : P.b + P.k - 2 ≤ i) (hs : s < P.d) :
    i * P.d - s ∈ generated P.a P.b P.d := by
  let r : Fin P.d := ⟨s, hs⟩
  obtain ⟨q, ⟨_, hleft, hright⟩, _⟩ := P.residue_witness r
  have hcap := (kb_pair_bound P hb q).trans (Nat.mul_le_mul_right P.d hi)
  have hresR : P.W q.1 q.2 % P.d = s := hright.1.2
  have hrem := Nat.mod_le (P.W q.1 q.2) P.d
  rw [hresR] at hrem
  have hle : P.L q.1 q.2 ≤ i * P.d - s := by omega
  have hbpos : 0 < P.b := P.a_pos.trans P.a_lt_b
  have hk := P.k_ge
  have hiStart : i - 1 + 1 = i := by omega
  have hiMul : (i - 1) * P.d + P.d = i * P.d := by
    calc
      (i - 1) * P.d + P.d = (i - 1 + 1) * P.d := by rw [Nat.add_mul, one_mul]
      _ = i * P.d := congrArg (fun m : ℕ => m * P.d) hiStart
  have hform : i * P.d - s = (P.d - s) + (i - 1) * P.d := by omega
  have hresN : (i * P.d - s) % P.d = (P.negRes r : ℕ) := by
    change (i * P.d - s) % P.d = (P.d - s) % P.d
    rw [hform, Nat.add_mul_mod_self_right]
  exact kb_add_multiple P.a P.b P.d _ _ hleft.1.1 (hleft.1.2.trans hresN.symm) hle

private theorem kb_right_tail (P : CKApery.Params) (hb : P.b ≤ P.d)
    {j s : ℕ} (hj : P.b + P.k - 2 ≤ j) (hs : s < P.d) :
    j * P.d + s ∈ generated (P.d - P.a) (P.d - P.b) P.d := by
  let r : Fin P.d := ⟨s, hs⟩
  obtain ⟨q, ⟨_, _, hright⟩, _⟩ := P.residue_witness r
  have hcap := (kb_pair_bound P hb q).trans (Nat.mul_le_mul_right P.d hj)
  have hle : P.W q.1 q.2 ≤ j * P.d + s := by omega
  have hresN : (j * P.d + s) % P.d = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hw : P.W q.1 q.2 % P.d = s := hright.1.2
  exact kb_add_multiple _ _ P.d _ _ hright.1.1 (hw.trans hresN.symm) hle

-- Pass the decidability arguments explicitly so they can be inferred from the
-- unfolded counts, including the classical instances in leftCount and rightCount.
private theorem kb_intervalCount_congr {d : ℕ} {f g : ℕ → Prop}
    (decF : DecidablePred f) (decG : DecidablePred g)
    (h : ∀ s, 1 ≤ s → s < d → (f s ↔ g s)) :
    @intervalCount d f decF = @intervalCount d g decG := by
  simp only [intervalCount, Finset.product_eq_sprod]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e he
  have hlo : 1 ≤ e.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp he).1).1
  have hhi : e.2 < d := (Finset.mem_Ico.mp (Finset.mem_product.mp he).2).2
  have hinside (s : ℕ) (hs : s ∈ Finset.Icc e.1 e.2) : f s ↔ g s := by
    have hbounds := Finset.mem_Icc.mp hs
    exact h s (hlo.trans hbounds.1) (hbounds.2.trans_lt hhi)
  constructor
  · rintro ⟨horder, hall⟩
    exact ⟨horder, fun s hs => (hinside s hs).mp (hall s hs)⟩
  · rintro ⟨horder, hall⟩
    exact ⟨horder, fun s hs => (hinside s hs).mpr (hall s hs)⟩

private theorem kb_intervalCount_zero {d : ℕ} {f : ℕ → Prop} (decF : DecidablePred f)
    (h : ∀ s, 1 ≤ s → s < d → ¬ f s) : @intervalCount d f decF = 0 := by
  simp only [intervalCount, Finset.product_eq_sprod, Finset.card_filter_eq_zero_iff]
  intro e he hholes
  have hbounds := Finset.mem_Ico.mp (Finset.mem_product.mp he).1
  exact h e.1 hbounds.1 hbounds.2 (hholes.2 e.1 (Finset.mem_Icc.mpr ⟨le_rfl, hholes.1⟩))

private theorem kb_false_iff_not {flag : Bool} {p : Prop} (h : flag = true ↔ p) :
    flag = false ↔ ¬ p := by
  cases flag <;> simp_all

/-- The bounded evaluator in the original publication target computes the entire spectrum. -/
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro a b k ha hab hc hk
  dsimp only
  let P : CKApery.Params := ⟨a, b, k, ha, hab, hc, hk⟩
  have hbpos : 0 < b := ha.trans hab
  have hb : b ≤ k * b := by
    simpa using Nat.mul_le_mul_right b (show 1 ≤ k by omega)
  have hd : 0 < P.d := hbpos.trans_le hb
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [leftCount]
    refine kb_intervalCount_zero _ ?_
    exact fun s _ hs H => H (kb_left_tail P hb hi hs)
  · intro j hj
    simp only [rightCount]
    refine kb_intervalCount_zero _ ?_
    exact fun s _ hs H => H (kb_right_tail P hb hj hs)
  · simp only [evaluate]
    have hleft :
        (fun i => intervalCount (k * b) (fun s =>
          hasRepresentative b k a b (i * (k * b) - s) = false)) = leftCount a b k := by
      funext i
      simp only [leftCount]
      refine kb_intervalCount_congr _ _ ?_
      exact fun s _ _ => kb_false_iff_not (kb_left_test P hd (i * (k * b) - s))
    have hright :
        (fun j => intervalCount (k * b) (fun s =>
          hasRepresentative b k (k * b - a) (k * b - b) (j * (k * b) + s) = false)) =
          rightCount a b k := by
      funext j
      simp only [rightCount]
      refine kb_intervalCount_congr _ _ ?_
      exact fun s _ _ => kb_false_iff_not (kb_right_test P hd (j * (k * b) + s))
    rw [hleft, hright]
