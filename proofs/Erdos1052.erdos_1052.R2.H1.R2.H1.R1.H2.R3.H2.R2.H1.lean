import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R3.H2.R2
-- Credit: @Doraneko80
-- If an odd prime p divides 1 + q^r with r even, then -1 is a square mod p,
-- so the element q^(r/2) has order 4; Fermat gives 4 | p-1, i.e. p = 1 mod 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p q r hp hp2 hr hd

  haveI : Fact p.Prime := ⟨hp⟩
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have h3 : (-1 : ZMod p) + 1 = 1 + 1 := by rw [h]
      have h4 : (-1 : ZMod p) + 1 = 0 := by ring
      rw [h4] at h3
      rw [show (2 : ZMod p) = 1 + 1 by ring]
      exact h3.symm
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
    · exact hp.ne_one h1
    · exact hp2 h1
  have h0 : (1 : ZMod p) + (q : ZMod p) ^ r = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hd
    rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
  have hxr : (q : ZMod p) ^ r = -1 := by
    rw [add_comm] at h0
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨s, hs⟩ := hr
  have hx2 : ((q : ZMod p) ^ s) ^ 2 = -1 := by
    have h : (q : ZMod p) ^ (s + s) = -1 := by rw [← hs]; exact hxr
    rw [pow_add] at h
    rw [pow_two]; exact h
  set x : ZMod p := (q : ZMod p) ^ s with hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hx2
    rw [pow_two, zero_mul] at hx2
    have hneg : (-1 : ZMod p) = 0 := hx2.symm
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg hneg
      simpa using this
    exact one_ne_zero h1
  have hx4 : x ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hx2]
    ring
  have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hx4
  have hord0 : orderOf x ≠ 0 := by
    intro h
    rw [h, Nat.zero_dvd] at hdvd4
    exact absurd hdvd4 (by norm_num)
  have hne1 : orderOf x ≠ 1 := by
    intro h
    have h1 : x ^ 1 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h])
    rw [pow_one] at h1
    have : x ^ 2 = 1 := by rw [h1, one_pow]
    rw [hx2] at this
    exact hne this
  have hne2 : orderOf x ≠ 2 := by
    intro h
    have h1 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [h])
    rw [hx2] at h1
    exact hne h1
  have hne3 : orderOf x ≠ 3 := by
    intro h
    rw [h] at hdvd4
    norm_num at hdvd4
  have hord4 : orderOf x = 4 := by
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
    have hpos : 0 < orderOf x := Nat.pos_of_ne_zero hord0
    omega
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h4dvd : 4 ∣ p - 1 := by
    rw [← hord4]
    exact orderOf_dvd_iff_pow_eq_one.mpr hfermat
  have hp2le : 2 ≤ p := hp.two_le
  omega
