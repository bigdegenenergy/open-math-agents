import OMAReductions.R_oeis_a081169_R1_H4_R1
import Mathlib

/-!
Each class `y = 8192 t + r` is followed symbolically. Every iterate has the form `A t + B` with
`A` even, so the parity of the iterate is the parity of `B`, fixed by `r`. After a fixed number of
steps `A < 8192` and `B < r`, so the iterate is below `y` for every `t`.
-/

namespace OMA.Q4A081169

open OMA.S_oeis_a081169

lemma sd (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 0 ∧ A = 2 * a ∧ B = 2 * b) :
    tmap (A * t + B) = a * t + b := by
  obtain ⟨_, _, rfl, rfl⟩ := h
  rw [show 2 * a * t + 2 * b = 2 * (a * t + b) by ring]
  generalize a * t + b = x
  unfold tmap
  rw [if_pos (by omega)]
  omega

lemma sm (A B a b t : ℕ) (h : A % 2 = 0 ∧ B % 2 = 1 ∧ a = 3 * A ∧ b = 3 * B - 1) :
    tmap (A * t + B) = a * t + b := by
  obtain ⟨hA, hB, rfl, rfl⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, A = 2 * q := ⟨A / 2, by omega⟩
  rw [show 3 * (2 * q) * t = 6 * (q * t) by ring, show 2 * q * t = 2 * (q * t) by ring]
  generalize q * t = x
  unfold tmap
  rw [if_neg (by omega)]
  omega

lemma d209 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 209) < 8192 * t + 209 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 209 24576 626 t (by decide),
    Function.iterate_succ_apply, sd 24576 626 12288 313 t (by decide),
    Function.iterate_succ_apply, sm 12288 313 36864 938 t (by decide),
    Function.iterate_succ_apply, sd 36864 938 18432 469 t (by decide),
    Function.iterate_succ_apply, sm 18432 469 55296 1406 t (by decide),
    Function.iterate_succ_apply, sd 55296 1406 27648 703 t (by decide),
    Function.iterate_succ_apply, sm 27648 703 82944 2108 t (by decide),
    Function.iterate_succ_apply, sd 82944 2108 41472 1054 t (by decide),
    Function.iterate_succ_apply, sd 41472 1054 20736 527 t (by decide),
    Function.iterate_succ_apply, sm 20736 527 62208 1580 t (by decide),
    Function.iterate_succ_apply, sd 62208 1580 31104 790 t (by decide),
    Function.iterate_succ_apply, sd 31104 790 15552 395 t (by decide),
    Function.iterate_succ_apply, sm 15552 395 46656 1184 t (by decide),
    Function.iterate_succ_apply, sd 46656 1184 23328 592 t (by decide),
    Function.iterate_succ_apply, sd 23328 592 11664 296 t (by decide),
    Function.iterate_succ_apply, sd 11664 296 5832 148 t (by decide), Function.iterate_zero_apply]
  omega

lemma d225 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 225) < 8192 * t + 225 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 225 24576 674 t (by decide),
    Function.iterate_succ_apply, sd 24576 674 12288 337 t (by decide),
    Function.iterate_succ_apply, sm 12288 337 36864 1010 t (by decide),
    Function.iterate_succ_apply, sd 36864 1010 18432 505 t (by decide),
    Function.iterate_succ_apply, sm 18432 505 55296 1514 t (by decide),
    Function.iterate_succ_apply, sd 55296 1514 27648 757 t (by decide),
    Function.iterate_succ_apply, sm 27648 757 82944 2270 t (by decide),
    Function.iterate_succ_apply, sd 82944 2270 41472 1135 t (by decide),
    Function.iterate_succ_apply, sm 41472 1135 124416 3404 t (by decide),
    Function.iterate_succ_apply, sd 124416 3404 62208 1702 t (by decide),
    Function.iterate_succ_apply, sd 62208 1702 31104 851 t (by decide),
    Function.iterate_succ_apply, sm 31104 851 93312 2552 t (by decide),
    Function.iterate_succ_apply, sd 93312 2552 46656 1276 t (by decide),
    Function.iterate_succ_apply, sd 46656 1276 23328 638 t (by decide),
    Function.iterate_succ_apply, sd 23328 638 11664 319 t (by decide),
    Function.iterate_succ_apply, sm 11664 319 34992 956 t (by decide),
    Function.iterate_succ_apply, sd 34992 956 17496 478 t (by decide),
    Function.iterate_succ_apply, sd 17496 478 8748 239 t (by decide),
    Function.iterate_succ_apply, sm 8748 239 26244 716 t (by decide),
    Function.iterate_succ_apply, sd 26244 716 13122 358 t (by decide),
    Function.iterate_succ_apply, sd 13122 358 6561 179 t (by decide), Function.iterate_zero_apply]
  omega

lemma d449 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 449) < 8192 * t + 449 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 449 24576 1346 t (by decide),
    Function.iterate_succ_apply, sd 24576 1346 12288 673 t (by decide),
    Function.iterate_succ_apply, sm 12288 673 36864 2018 t (by decide),
    Function.iterate_succ_apply, sd 36864 2018 18432 1009 t (by decide),
    Function.iterate_succ_apply, sm 18432 1009 55296 3026 t (by decide),
    Function.iterate_succ_apply, sd 55296 3026 27648 1513 t (by decide),
    Function.iterate_succ_apply, sm 27648 1513 82944 4538 t (by decide),
    Function.iterate_succ_apply, sd 82944 4538 41472 2269 t (by decide),
    Function.iterate_succ_apply, sm 41472 2269 124416 6806 t (by decide),
    Function.iterate_succ_apply, sd 124416 6806 62208 3403 t (by decide),
    Function.iterate_succ_apply, sm 62208 3403 186624 10208 t (by decide),
    Function.iterate_succ_apply, sd 186624 10208 93312 5104 t (by decide),
    Function.iterate_succ_apply, sd 93312 5104 46656 2552 t (by decide),
    Function.iterate_succ_apply, sd 46656 2552 23328 1276 t (by decide),
    Function.iterate_succ_apply, sd 23328 1276 11664 638 t (by decide),
    Function.iterate_succ_apply, sd 11664 638 5832 319 t (by decide), Function.iterate_zero_apply]
  omega

lemma d737 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 737) < 8192 * t + 737 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 737 24576 2210 t (by decide),
    Function.iterate_succ_apply, sd 24576 2210 12288 1105 t (by decide),
    Function.iterate_succ_apply, sm 12288 1105 36864 3314 t (by decide),
    Function.iterate_succ_apply, sd 36864 3314 18432 1657 t (by decide),
    Function.iterate_succ_apply, sm 18432 1657 55296 4970 t (by decide),
    Function.iterate_succ_apply, sd 55296 4970 27648 2485 t (by decide),
    Function.iterate_succ_apply, sm 27648 2485 82944 7454 t (by decide),
    Function.iterate_succ_apply, sd 82944 7454 41472 3727 t (by decide),
    Function.iterate_succ_apply, sm 41472 3727 124416 11180 t (by decide),
    Function.iterate_succ_apply, sd 124416 11180 62208 5590 t (by decide),
    Function.iterate_succ_apply, sd 62208 5590 31104 2795 t (by decide),
    Function.iterate_succ_apply, sm 31104 2795 93312 8384 t (by decide),
    Function.iterate_succ_apply, sd 93312 8384 46656 4192 t (by decide),
    Function.iterate_succ_apply, sd 46656 4192 23328 2096 t (by decide),
    Function.iterate_succ_apply, sd 23328 2096 11664 1048 t (by decide),
    Function.iterate_succ_apply, sd 11664 1048 5832 524 t (by decide), Function.iterate_zero_apply]
  omega

lemma d977 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 977) < 8192 * t + 977 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 977 24576 2930 t (by decide),
    Function.iterate_succ_apply, sd 24576 2930 12288 1465 t (by decide),
    Function.iterate_succ_apply, sm 12288 1465 36864 4394 t (by decide),
    Function.iterate_succ_apply, sd 36864 4394 18432 2197 t (by decide),
    Function.iterate_succ_apply, sm 18432 2197 55296 6590 t (by decide),
    Function.iterate_succ_apply, sd 55296 6590 27648 3295 t (by decide),
    Function.iterate_succ_apply, sm 27648 3295 82944 9884 t (by decide),
    Function.iterate_succ_apply, sd 82944 9884 41472 4942 t (by decide),
    Function.iterate_succ_apply, sd 41472 4942 20736 2471 t (by decide),
    Function.iterate_succ_apply, sm 20736 2471 62208 7412 t (by decide),
    Function.iterate_succ_apply, sd 62208 7412 31104 3706 t (by decide),
    Function.iterate_succ_apply, sd 31104 3706 15552 1853 t (by decide),
    Function.iterate_succ_apply, sm 15552 1853 46656 5558 t (by decide),
    Function.iterate_succ_apply, sd 46656 5558 23328 2779 t (by decide),
    Function.iterate_succ_apply, sm 23328 2779 69984 8336 t (by decide),
    Function.iterate_succ_apply, sd 69984 8336 34992 4168 t (by decide),
    Function.iterate_succ_apply, sd 34992 4168 17496 2084 t (by decide),
    Function.iterate_succ_apply, sd 17496 2084 8748 1042 t (by decide),
    Function.iterate_succ_apply, sd 8748 1042 4374 521 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1233 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1233) < 8192 * t + 1233 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1233 24576 3698 t (by decide),
    Function.iterate_succ_apply, sd 24576 3698 12288 1849 t (by decide),
    Function.iterate_succ_apply, sm 12288 1849 36864 5546 t (by decide),
    Function.iterate_succ_apply, sd 36864 5546 18432 2773 t (by decide),
    Function.iterate_succ_apply, sm 18432 2773 55296 8318 t (by decide),
    Function.iterate_succ_apply, sd 55296 8318 27648 4159 t (by decide),
    Function.iterate_succ_apply, sm 27648 4159 82944 12476 t (by decide),
    Function.iterate_succ_apply, sd 82944 12476 41472 6238 t (by decide),
    Function.iterate_succ_apply, sd 41472 6238 20736 3119 t (by decide),
    Function.iterate_succ_apply, sm 20736 3119 62208 9356 t (by decide),
    Function.iterate_succ_apply, sd 62208 9356 31104 4678 t (by decide),
    Function.iterate_succ_apply, sd 31104 4678 15552 2339 t (by decide),
    Function.iterate_succ_apply, sm 15552 2339 46656 7016 t (by decide),
    Function.iterate_succ_apply, sd 46656 7016 23328 3508 t (by decide),
    Function.iterate_succ_apply, sd 23328 3508 11664 1754 t (by decide),
    Function.iterate_succ_apply, sd 11664 1754 5832 877 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1473 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1473) < 8192 * t + 1473 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1473 24576 4418 t (by decide),
    Function.iterate_succ_apply, sd 24576 4418 12288 2209 t (by decide),
    Function.iterate_succ_apply, sm 12288 2209 36864 6626 t (by decide),
    Function.iterate_succ_apply, sd 36864 6626 18432 3313 t (by decide),
    Function.iterate_succ_apply, sm 18432 3313 55296 9938 t (by decide),
    Function.iterate_succ_apply, sd 55296 9938 27648 4969 t (by decide),
    Function.iterate_succ_apply, sm 27648 4969 82944 14906 t (by decide),
    Function.iterate_succ_apply, sd 82944 14906 41472 7453 t (by decide),
    Function.iterate_succ_apply, sm 41472 7453 124416 22358 t (by decide),
    Function.iterate_succ_apply, sd 124416 22358 62208 11179 t (by decide),
    Function.iterate_succ_apply, sm 62208 11179 186624 33536 t (by decide),
    Function.iterate_succ_apply, sd 186624 33536 93312 16768 t (by decide),
    Function.iterate_succ_apply, sd 93312 16768 46656 8384 t (by decide),
    Function.iterate_succ_apply, sd 46656 8384 23328 4192 t (by decide),
    Function.iterate_succ_apply, sd 23328 4192 11664 2096 t (by decide),
    Function.iterate_succ_apply, sd 11664 2096 5832 1048 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1505 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1505) < 8192 * t + 1505 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1505 24576 4514 t (by decide),
    Function.iterate_succ_apply, sd 24576 4514 12288 2257 t (by decide),
    Function.iterate_succ_apply, sm 12288 2257 36864 6770 t (by decide),
    Function.iterate_succ_apply, sd 36864 6770 18432 3385 t (by decide),
    Function.iterate_succ_apply, sm 18432 3385 55296 10154 t (by decide),
    Function.iterate_succ_apply, sd 55296 10154 27648 5077 t (by decide),
    Function.iterate_succ_apply, sm 27648 5077 82944 15230 t (by decide),
    Function.iterate_succ_apply, sd 82944 15230 41472 7615 t (by decide),
    Function.iterate_succ_apply, sm 41472 7615 124416 22844 t (by decide),
    Function.iterate_succ_apply, sd 124416 22844 62208 11422 t (by decide),
    Function.iterate_succ_apply, sd 62208 11422 31104 5711 t (by decide),
    Function.iterate_succ_apply, sm 31104 5711 93312 17132 t (by decide),
    Function.iterate_succ_apply, sd 93312 17132 46656 8566 t (by decide),
    Function.iterate_succ_apply, sd 46656 8566 23328 4283 t (by decide),
    Function.iterate_succ_apply, sm 23328 4283 69984 12848 t (by decide),
    Function.iterate_succ_apply, sd 69984 12848 34992 6424 t (by decide),
    Function.iterate_succ_apply, sd 34992 6424 17496 3212 t (by decide),
    Function.iterate_succ_apply, sd 17496 3212 8748 1606 t (by decide),
    Function.iterate_succ_apply, sd 8748 1606 4374 803 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1509 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1509) < 8192 * t + 1509 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1509 24576 4526 t (by decide),
    Function.iterate_succ_apply, sd 24576 4526 12288 2263 t (by decide),
    Function.iterate_succ_apply, sm 12288 2263 36864 6788 t (by decide),
    Function.iterate_succ_apply, sd 36864 6788 18432 3394 t (by decide),
    Function.iterate_succ_apply, sd 18432 3394 9216 1697 t (by decide),
    Function.iterate_succ_apply, sm 9216 1697 27648 5090 t (by decide),
    Function.iterate_succ_apply, sd 27648 5090 13824 2545 t (by decide),
    Function.iterate_succ_apply, sm 13824 2545 41472 7634 t (by decide),
    Function.iterate_succ_apply, sd 41472 7634 20736 3817 t (by decide),
    Function.iterate_succ_apply, sm 20736 3817 62208 11450 t (by decide),
    Function.iterate_succ_apply, sd 62208 11450 31104 5725 t (by decide),
    Function.iterate_succ_apply, sm 31104 5725 93312 17174 t (by decide),
    Function.iterate_succ_apply, sd 93312 17174 46656 8587 t (by decide),
    Function.iterate_succ_apply, sm 46656 8587 139968 25760 t (by decide),
    Function.iterate_succ_apply, sd 139968 25760 69984 12880 t (by decide),
    Function.iterate_succ_apply, sd 69984 12880 34992 6440 t (by decide),
    Function.iterate_succ_apply, sd 34992 6440 17496 3220 t (by decide),
    Function.iterate_succ_apply, sd 17496 3220 8748 1610 t (by decide),
    Function.iterate_succ_apply, sd 8748 1610 4374 805 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1745 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1745) < 8192 * t + 1745 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1745 24576 5234 t (by decide),
    Function.iterate_succ_apply, sd 24576 5234 12288 2617 t (by decide),
    Function.iterate_succ_apply, sm 12288 2617 36864 7850 t (by decide),
    Function.iterate_succ_apply, sd 36864 7850 18432 3925 t (by decide),
    Function.iterate_succ_apply, sm 18432 3925 55296 11774 t (by decide),
    Function.iterate_succ_apply, sd 55296 11774 27648 5887 t (by decide),
    Function.iterate_succ_apply, sm 27648 5887 82944 17660 t (by decide),
    Function.iterate_succ_apply, sd 82944 17660 41472 8830 t (by decide),
    Function.iterate_succ_apply, sd 41472 8830 20736 4415 t (by decide),
    Function.iterate_succ_apply, sm 20736 4415 62208 13244 t (by decide),
    Function.iterate_succ_apply, sd 62208 13244 31104 6622 t (by decide),
    Function.iterate_succ_apply, sd 31104 6622 15552 3311 t (by decide),
    Function.iterate_succ_apply, sm 15552 3311 46656 9932 t (by decide),
    Function.iterate_succ_apply, sd 46656 9932 23328 4966 t (by decide),
    Function.iterate_succ_apply, sd 23328 4966 11664 2483 t (by decide),
    Function.iterate_succ_apply, sm 11664 2483 34992 7448 t (by decide),
    Function.iterate_succ_apply, sd 34992 7448 17496 3724 t (by decide),
    Function.iterate_succ_apply, sd 17496 3724 8748 1862 t (by decide),
    Function.iterate_succ_apply, sd 8748 1862 4374 931 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1761 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 1761) < 8192 * t + 1761 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 1761 24576 5282 t (by decide),
    Function.iterate_succ_apply, sd 24576 5282 12288 2641 t (by decide),
    Function.iterate_succ_apply, sm 12288 2641 36864 7922 t (by decide),
    Function.iterate_succ_apply, sd 36864 7922 18432 3961 t (by decide),
    Function.iterate_succ_apply, sm 18432 3961 55296 11882 t (by decide),
    Function.iterate_succ_apply, sd 55296 11882 27648 5941 t (by decide),
    Function.iterate_succ_apply, sm 27648 5941 82944 17822 t (by decide),
    Function.iterate_succ_apply, sd 82944 17822 41472 8911 t (by decide),
    Function.iterate_succ_apply, sm 41472 8911 124416 26732 t (by decide),
    Function.iterate_succ_apply, sd 124416 26732 62208 13366 t (by decide),
    Function.iterate_succ_apply, sd 62208 13366 31104 6683 t (by decide),
    Function.iterate_succ_apply, sm 31104 6683 93312 20048 t (by decide),
    Function.iterate_succ_apply, sd 93312 20048 46656 10024 t (by decide),
    Function.iterate_succ_apply, sd 46656 10024 23328 5012 t (by decide),
    Function.iterate_succ_apply, sd 23328 5012 11664 2506 t (by decide),
    Function.iterate_succ_apply, sd 11664 2506 5832 1253 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2241 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2241) < 8192 * t + 2241 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2241 24576 6722 t (by decide),
    Function.iterate_succ_apply, sd 24576 6722 12288 3361 t (by decide),
    Function.iterate_succ_apply, sm 12288 3361 36864 10082 t (by decide),
    Function.iterate_succ_apply, sd 36864 10082 18432 5041 t (by decide),
    Function.iterate_succ_apply, sm 18432 5041 55296 15122 t (by decide),
    Function.iterate_succ_apply, sd 55296 15122 27648 7561 t (by decide),
    Function.iterate_succ_apply, sm 27648 7561 82944 22682 t (by decide),
    Function.iterate_succ_apply, sd 82944 22682 41472 11341 t (by decide),
    Function.iterate_succ_apply, sm 41472 11341 124416 34022 t (by decide),
    Function.iterate_succ_apply, sd 124416 34022 62208 17011 t (by decide),
    Function.iterate_succ_apply, sm 62208 17011 186624 51032 t (by decide),
    Function.iterate_succ_apply, sd 186624 51032 93312 25516 t (by decide),
    Function.iterate_succ_apply, sd 93312 25516 46656 12758 t (by decide),
    Function.iterate_succ_apply, sd 46656 12758 23328 6379 t (by decide),
    Function.iterate_succ_apply, sm 23328 6379 69984 19136 t (by decide),
    Function.iterate_succ_apply, sd 69984 19136 34992 9568 t (by decide),
    Function.iterate_succ_apply, sd 34992 9568 17496 4784 t (by decide),
    Function.iterate_succ_apply, sd 17496 4784 8748 2392 t (by decide),
    Function.iterate_succ_apply, sd 8748 2392 4374 1196 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2257 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2257) < 8192 * t + 2257 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2257 24576 6770 t (by decide),
    Function.iterate_succ_apply, sd 24576 6770 12288 3385 t (by decide),
    Function.iterate_succ_apply, sm 12288 3385 36864 10154 t (by decide),
    Function.iterate_succ_apply, sd 36864 10154 18432 5077 t (by decide),
    Function.iterate_succ_apply, sm 18432 5077 55296 15230 t (by decide),
    Function.iterate_succ_apply, sd 55296 15230 27648 7615 t (by decide),
    Function.iterate_succ_apply, sm 27648 7615 82944 22844 t (by decide),
    Function.iterate_succ_apply, sd 82944 22844 41472 11422 t (by decide),
    Function.iterate_succ_apply, sd 41472 11422 20736 5711 t (by decide),
    Function.iterate_succ_apply, sm 20736 5711 62208 17132 t (by decide),
    Function.iterate_succ_apply, sd 62208 17132 31104 8566 t (by decide),
    Function.iterate_succ_apply, sd 31104 8566 15552 4283 t (by decide),
    Function.iterate_succ_apply, sm 15552 4283 46656 12848 t (by decide),
    Function.iterate_succ_apply, sd 46656 12848 23328 6424 t (by decide),
    Function.iterate_succ_apply, sd 23328 6424 11664 3212 t (by decide),
    Function.iterate_succ_apply, sd 11664 3212 5832 1606 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2273 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2273) < 8192 * t + 2273 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2273 24576 6818 t (by decide),
    Function.iterate_succ_apply, sd 24576 6818 12288 3409 t (by decide),
    Function.iterate_succ_apply, sm 12288 3409 36864 10226 t (by decide),
    Function.iterate_succ_apply, sd 36864 10226 18432 5113 t (by decide),
    Function.iterate_succ_apply, sm 18432 5113 55296 15338 t (by decide),
    Function.iterate_succ_apply, sd 55296 15338 27648 7669 t (by decide),
    Function.iterate_succ_apply, sm 27648 7669 82944 23006 t (by decide),
    Function.iterate_succ_apply, sd 82944 23006 41472 11503 t (by decide),
    Function.iterate_succ_apply, sm 41472 11503 124416 34508 t (by decide),
    Function.iterate_succ_apply, sd 124416 34508 62208 17254 t (by decide),
    Function.iterate_succ_apply, sd 62208 17254 31104 8627 t (by decide),
    Function.iterate_succ_apply, sm 31104 8627 93312 25880 t (by decide),
    Function.iterate_succ_apply, sd 93312 25880 46656 12940 t (by decide),
    Function.iterate_succ_apply, sd 46656 12940 23328 6470 t (by decide),
    Function.iterate_succ_apply, sd 23328 6470 11664 3235 t (by decide),
    Function.iterate_succ_apply, sm 11664 3235 34992 9704 t (by decide),
    Function.iterate_succ_apply, sd 34992 9704 17496 4852 t (by decide),
    Function.iterate_succ_apply, sd 17496 4852 8748 2426 t (by decide),
    Function.iterate_succ_apply, sd 8748 2426 4374 1213 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2497 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2497) < 8192 * t + 2497 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2497 24576 7490 t (by decide),
    Function.iterate_succ_apply, sd 24576 7490 12288 3745 t (by decide),
    Function.iterate_succ_apply, sm 12288 3745 36864 11234 t (by decide),
    Function.iterate_succ_apply, sd 36864 11234 18432 5617 t (by decide),
    Function.iterate_succ_apply, sm 18432 5617 55296 16850 t (by decide),
    Function.iterate_succ_apply, sd 55296 16850 27648 8425 t (by decide),
    Function.iterate_succ_apply, sm 27648 8425 82944 25274 t (by decide),
    Function.iterate_succ_apply, sd 82944 25274 41472 12637 t (by decide),
    Function.iterate_succ_apply, sm 41472 12637 124416 37910 t (by decide),
    Function.iterate_succ_apply, sd 124416 37910 62208 18955 t (by decide),
    Function.iterate_succ_apply, sm 62208 18955 186624 56864 t (by decide),
    Function.iterate_succ_apply, sd 186624 56864 93312 28432 t (by decide),
    Function.iterate_succ_apply, sd 93312 28432 46656 14216 t (by decide),
    Function.iterate_succ_apply, sd 46656 14216 23328 7108 t (by decide),
    Function.iterate_succ_apply, sd 23328 7108 11664 3554 t (by decide),
    Function.iterate_succ_apply, sd 11664 3554 5832 1777 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2753 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2753) < 8192 * t + 2753 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2753 24576 8258 t (by decide),
    Function.iterate_succ_apply, sd 24576 8258 12288 4129 t (by decide),
    Function.iterate_succ_apply, sm 12288 4129 36864 12386 t (by decide),
    Function.iterate_succ_apply, sd 36864 12386 18432 6193 t (by decide),
    Function.iterate_succ_apply, sm 18432 6193 55296 18578 t (by decide),
    Function.iterate_succ_apply, sd 55296 18578 27648 9289 t (by decide),
    Function.iterate_succ_apply, sm 27648 9289 82944 27866 t (by decide),
    Function.iterate_succ_apply, sd 82944 27866 41472 13933 t (by decide),
    Function.iterate_succ_apply, sm 41472 13933 124416 41798 t (by decide),
    Function.iterate_succ_apply, sd 124416 41798 62208 20899 t (by decide),
    Function.iterate_succ_apply, sm 62208 20899 186624 62696 t (by decide),
    Function.iterate_succ_apply, sd 186624 62696 93312 31348 t (by decide),
    Function.iterate_succ_apply, sd 93312 31348 46656 15674 t (by decide),
    Function.iterate_succ_apply, sd 46656 15674 23328 7837 t (by decide),
    Function.iterate_succ_apply, sm 23328 7837 69984 23510 t (by decide),
    Function.iterate_succ_apply, sd 69984 23510 34992 11755 t (by decide),
    Function.iterate_succ_apply, sm 34992 11755 104976 35264 t (by decide),
    Function.iterate_succ_apply, sd 104976 35264 52488 17632 t (by decide),
    Function.iterate_succ_apply, sd 52488 17632 26244 8816 t (by decide),
    Function.iterate_succ_apply, sd 26244 8816 13122 4408 t (by decide),
    Function.iterate_succ_apply, sd 13122 4408 6561 2204 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2785 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 2785) < 8192 * t + 2785 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 2785 24576 8354 t (by decide),
    Function.iterate_succ_apply, sd 24576 8354 12288 4177 t (by decide),
    Function.iterate_succ_apply, sm 12288 4177 36864 12530 t (by decide),
    Function.iterate_succ_apply, sd 36864 12530 18432 6265 t (by decide),
    Function.iterate_succ_apply, sm 18432 6265 55296 18794 t (by decide),
    Function.iterate_succ_apply, sd 55296 18794 27648 9397 t (by decide),
    Function.iterate_succ_apply, sm 27648 9397 82944 28190 t (by decide),
    Function.iterate_succ_apply, sd 82944 28190 41472 14095 t (by decide),
    Function.iterate_succ_apply, sm 41472 14095 124416 42284 t (by decide),
    Function.iterate_succ_apply, sd 124416 42284 62208 21142 t (by decide),
    Function.iterate_succ_apply, sd 62208 21142 31104 10571 t (by decide),
    Function.iterate_succ_apply, sm 31104 10571 93312 31712 t (by decide),
    Function.iterate_succ_apply, sd 93312 31712 46656 15856 t (by decide),
    Function.iterate_succ_apply, sd 46656 15856 23328 7928 t (by decide),
    Function.iterate_succ_apply, sd 23328 7928 11664 3964 t (by decide),
    Function.iterate_succ_apply, sd 11664 3964 5832 1982 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3009 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3009) < 8192 * t + 3009 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3009 24576 9026 t (by decide),
    Function.iterate_succ_apply, sd 24576 9026 12288 4513 t (by decide),
    Function.iterate_succ_apply, sm 12288 4513 36864 13538 t (by decide),
    Function.iterate_succ_apply, sd 36864 13538 18432 6769 t (by decide),
    Function.iterate_succ_apply, sm 18432 6769 55296 20306 t (by decide),
    Function.iterate_succ_apply, sd 55296 20306 27648 10153 t (by decide),
    Function.iterate_succ_apply, sm 27648 10153 82944 30458 t (by decide),
    Function.iterate_succ_apply, sd 82944 30458 41472 15229 t (by decide),
    Function.iterate_succ_apply, sm 41472 15229 124416 45686 t (by decide),
    Function.iterate_succ_apply, sd 124416 45686 62208 22843 t (by decide),
    Function.iterate_succ_apply, sm 62208 22843 186624 68528 t (by decide),
    Function.iterate_succ_apply, sd 186624 68528 93312 34264 t (by decide),
    Function.iterate_succ_apply, sd 93312 34264 46656 17132 t (by decide),
    Function.iterate_succ_apply, sd 46656 17132 23328 8566 t (by decide),
    Function.iterate_succ_apply, sd 23328 8566 11664 4283 t (by decide),
    Function.iterate_succ_apply, sm 11664 4283 34992 12848 t (by decide),
    Function.iterate_succ_apply, sd 34992 12848 17496 6424 t (by decide),
    Function.iterate_succ_apply, sd 17496 6424 8748 3212 t (by decide),
    Function.iterate_succ_apply, sd 8748 3212 4374 1606 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3265 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3265) < 8192 * t + 3265 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3265 24576 9794 t (by decide),
    Function.iterate_succ_apply, sd 24576 9794 12288 4897 t (by decide),
    Function.iterate_succ_apply, sm 12288 4897 36864 14690 t (by decide),
    Function.iterate_succ_apply, sd 36864 14690 18432 7345 t (by decide),
    Function.iterate_succ_apply, sm 18432 7345 55296 22034 t (by decide),
    Function.iterate_succ_apply, sd 55296 22034 27648 11017 t (by decide),
    Function.iterate_succ_apply, sm 27648 11017 82944 33050 t (by decide),
    Function.iterate_succ_apply, sd 82944 33050 41472 16525 t (by decide),
    Function.iterate_succ_apply, sm 41472 16525 124416 49574 t (by decide),
    Function.iterate_succ_apply, sd 124416 49574 62208 24787 t (by decide),
    Function.iterate_succ_apply, sm 62208 24787 186624 74360 t (by decide),
    Function.iterate_succ_apply, sd 186624 74360 93312 37180 t (by decide),
    Function.iterate_succ_apply, sd 93312 37180 46656 18590 t (by decide),
    Function.iterate_succ_apply, sd 46656 18590 23328 9295 t (by decide),
    Function.iterate_succ_apply, sm 23328 9295 69984 27884 t (by decide),
    Function.iterate_succ_apply, sd 69984 27884 34992 13942 t (by decide),
    Function.iterate_succ_apply, sd 34992 13942 17496 6971 t (by decide),
    Function.iterate_succ_apply, sm 17496 6971 52488 20912 t (by decide),
    Function.iterate_succ_apply, sd 52488 20912 26244 10456 t (by decide),
    Function.iterate_succ_apply, sd 26244 10456 13122 5228 t (by decide),
    Function.iterate_succ_apply, sd 13122 5228 6561 2614 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3281 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3281) < 8192 * t + 3281 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3281 24576 9842 t (by decide),
    Function.iterate_succ_apply, sd 24576 9842 12288 4921 t (by decide),
    Function.iterate_succ_apply, sm 12288 4921 36864 14762 t (by decide),
    Function.iterate_succ_apply, sd 36864 14762 18432 7381 t (by decide),
    Function.iterate_succ_apply, sm 18432 7381 55296 22142 t (by decide),
    Function.iterate_succ_apply, sd 55296 22142 27648 11071 t (by decide),
    Function.iterate_succ_apply, sm 27648 11071 82944 33212 t (by decide),
    Function.iterate_succ_apply, sd 82944 33212 41472 16606 t (by decide),
    Function.iterate_succ_apply, sd 41472 16606 20736 8303 t (by decide),
    Function.iterate_succ_apply, sm 20736 8303 62208 24908 t (by decide),
    Function.iterate_succ_apply, sd 62208 24908 31104 12454 t (by decide),
    Function.iterate_succ_apply, sd 31104 12454 15552 6227 t (by decide),
    Function.iterate_succ_apply, sm 15552 6227 46656 18680 t (by decide),
    Function.iterate_succ_apply, sd 46656 18680 23328 9340 t (by decide),
    Function.iterate_succ_apply, sd 23328 9340 11664 4670 t (by decide),
    Function.iterate_succ_apply, sd 11664 4670 5832 2335 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3521 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3521) < 8192 * t + 3521 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3521 24576 10562 t (by decide),
    Function.iterate_succ_apply, sd 24576 10562 12288 5281 t (by decide),
    Function.iterate_succ_apply, sm 12288 5281 36864 15842 t (by decide),
    Function.iterate_succ_apply, sd 36864 15842 18432 7921 t (by decide),
    Function.iterate_succ_apply, sm 18432 7921 55296 23762 t (by decide),
    Function.iterate_succ_apply, sd 55296 23762 27648 11881 t (by decide),
    Function.iterate_succ_apply, sm 27648 11881 82944 35642 t (by decide),
    Function.iterate_succ_apply, sd 82944 35642 41472 17821 t (by decide),
    Function.iterate_succ_apply, sm 41472 17821 124416 53462 t (by decide),
    Function.iterate_succ_apply, sd 124416 53462 62208 26731 t (by decide),
    Function.iterate_succ_apply, sm 62208 26731 186624 80192 t (by decide),
    Function.iterate_succ_apply, sd 186624 80192 93312 40096 t (by decide),
    Function.iterate_succ_apply, sd 93312 40096 46656 20048 t (by decide),
    Function.iterate_succ_apply, sd 46656 20048 23328 10024 t (by decide),
    Function.iterate_succ_apply, sd 23328 10024 11664 5012 t (by decide),
    Function.iterate_succ_apply, sd 11664 5012 5832 2506 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3809 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 3809) < 8192 * t + 3809 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 3809 24576 11426 t (by decide),
    Function.iterate_succ_apply, sd 24576 11426 12288 5713 t (by decide),
    Function.iterate_succ_apply, sm 12288 5713 36864 17138 t (by decide),
    Function.iterate_succ_apply, sd 36864 17138 18432 8569 t (by decide),
    Function.iterate_succ_apply, sm 18432 8569 55296 25706 t (by decide),
    Function.iterate_succ_apply, sd 55296 25706 27648 12853 t (by decide),
    Function.iterate_succ_apply, sm 27648 12853 82944 38558 t (by decide),
    Function.iterate_succ_apply, sd 82944 38558 41472 19279 t (by decide),
    Function.iterate_succ_apply, sm 41472 19279 124416 57836 t (by decide),
    Function.iterate_succ_apply, sd 124416 57836 62208 28918 t (by decide),
    Function.iterate_succ_apply, sd 62208 28918 31104 14459 t (by decide),
    Function.iterate_succ_apply, sm 31104 14459 93312 43376 t (by decide),
    Function.iterate_succ_apply, sd 93312 43376 46656 21688 t (by decide),
    Function.iterate_succ_apply, sd 46656 21688 23328 10844 t (by decide),
    Function.iterate_succ_apply, sd 23328 10844 11664 5422 t (by decide),
    Function.iterate_succ_apply, sd 11664 5422 5832 2711 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4033 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4033) < 8192 * t + 4033 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4033 24576 12098 t (by decide),
    Function.iterate_succ_apply, sd 24576 12098 12288 6049 t (by decide),
    Function.iterate_succ_apply, sm 12288 6049 36864 18146 t (by decide),
    Function.iterate_succ_apply, sd 36864 18146 18432 9073 t (by decide),
    Function.iterate_succ_apply, sm 18432 9073 55296 27218 t (by decide),
    Function.iterate_succ_apply, sd 55296 27218 27648 13609 t (by decide),
    Function.iterate_succ_apply, sm 27648 13609 82944 40826 t (by decide),
    Function.iterate_succ_apply, sd 82944 40826 41472 20413 t (by decide),
    Function.iterate_succ_apply, sm 41472 20413 124416 61238 t (by decide),
    Function.iterate_succ_apply, sd 124416 61238 62208 30619 t (by decide),
    Function.iterate_succ_apply, sm 62208 30619 186624 91856 t (by decide),
    Function.iterate_succ_apply, sd 186624 91856 93312 45928 t (by decide),
    Function.iterate_succ_apply, sd 93312 45928 46656 22964 t (by decide),
    Function.iterate_succ_apply, sd 46656 22964 23328 11482 t (by decide),
    Function.iterate_succ_apply, sd 23328 11482 11664 5741 t (by decide),
    Function.iterate_succ_apply, sm 11664 5741 34992 17222 t (by decide),
    Function.iterate_succ_apply, sd 34992 17222 17496 8611 t (by decide),
    Function.iterate_succ_apply, sm 17496 8611 52488 25832 t (by decide),
    Function.iterate_succ_apply, sd 52488 25832 26244 12916 t (by decide),
    Function.iterate_succ_apply, sd 26244 12916 13122 6458 t (by decide),
    Function.iterate_succ_apply, sd 13122 6458 6561 3229 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4289 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4289) < 8192 * t + 4289 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4289 24576 12866 t (by decide),
    Function.iterate_succ_apply, sd 24576 12866 12288 6433 t (by decide),
    Function.iterate_succ_apply, sm 12288 6433 36864 19298 t (by decide),
    Function.iterate_succ_apply, sd 36864 19298 18432 9649 t (by decide),
    Function.iterate_succ_apply, sm 18432 9649 55296 28946 t (by decide),
    Function.iterate_succ_apply, sd 55296 28946 27648 14473 t (by decide),
    Function.iterate_succ_apply, sm 27648 14473 82944 43418 t (by decide),
    Function.iterate_succ_apply, sd 82944 43418 41472 21709 t (by decide),
    Function.iterate_succ_apply, sm 41472 21709 124416 65126 t (by decide),
    Function.iterate_succ_apply, sd 124416 65126 62208 32563 t (by decide),
    Function.iterate_succ_apply, sm 62208 32563 186624 97688 t (by decide),
    Function.iterate_succ_apply, sd 186624 97688 93312 48844 t (by decide),
    Function.iterate_succ_apply, sd 93312 48844 46656 24422 t (by decide),
    Function.iterate_succ_apply, sd 46656 24422 23328 12211 t (by decide),
    Function.iterate_succ_apply, sm 23328 12211 69984 36632 t (by decide),
    Function.iterate_succ_apply, sd 69984 36632 34992 18316 t (by decide),
    Function.iterate_succ_apply, sd 34992 18316 17496 9158 t (by decide),
    Function.iterate_succ_apply, sd 17496 9158 8748 4579 t (by decide),
    Function.iterate_succ_apply, sm 8748 4579 26244 13736 t (by decide),
    Function.iterate_succ_apply, sd 26244 13736 13122 6868 t (by decide),
    Function.iterate_succ_apply, sd 13122 6868 6561 3434 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4305 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4305) < 8192 * t + 4305 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4305 24576 12914 t (by decide),
    Function.iterate_succ_apply, sd 24576 12914 12288 6457 t (by decide),
    Function.iterate_succ_apply, sm 12288 6457 36864 19370 t (by decide),
    Function.iterate_succ_apply, sd 36864 19370 18432 9685 t (by decide),
    Function.iterate_succ_apply, sm 18432 9685 55296 29054 t (by decide),
    Function.iterate_succ_apply, sd 55296 29054 27648 14527 t (by decide),
    Function.iterate_succ_apply, sm 27648 14527 82944 43580 t (by decide),
    Function.iterate_succ_apply, sd 82944 43580 41472 21790 t (by decide),
    Function.iterate_succ_apply, sd 41472 21790 20736 10895 t (by decide),
    Function.iterate_succ_apply, sm 20736 10895 62208 32684 t (by decide),
    Function.iterate_succ_apply, sd 62208 32684 31104 16342 t (by decide),
    Function.iterate_succ_apply, sd 31104 16342 15552 8171 t (by decide),
    Function.iterate_succ_apply, sm 15552 8171 46656 24512 t (by decide),
    Function.iterate_succ_apply, sd 46656 24512 23328 12256 t (by decide),
    Function.iterate_succ_apply, sd 23328 12256 11664 6128 t (by decide),
    Function.iterate_succ_apply, sd 11664 6128 5832 3064 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4545 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4545) < 8192 * t + 4545 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4545 24576 13634 t (by decide),
    Function.iterate_succ_apply, sd 24576 13634 12288 6817 t (by decide),
    Function.iterate_succ_apply, sm 12288 6817 36864 20450 t (by decide),
    Function.iterate_succ_apply, sd 36864 20450 18432 10225 t (by decide),
    Function.iterate_succ_apply, sm 18432 10225 55296 30674 t (by decide),
    Function.iterate_succ_apply, sd 55296 30674 27648 15337 t (by decide),
    Function.iterate_succ_apply, sm 27648 15337 82944 46010 t (by decide),
    Function.iterate_succ_apply, sd 82944 46010 41472 23005 t (by decide),
    Function.iterate_succ_apply, sm 41472 23005 124416 69014 t (by decide),
    Function.iterate_succ_apply, sd 124416 69014 62208 34507 t (by decide),
    Function.iterate_succ_apply, sm 62208 34507 186624 103520 t (by decide),
    Function.iterate_succ_apply, sd 186624 103520 93312 51760 t (by decide),
    Function.iterate_succ_apply, sd 93312 51760 46656 25880 t (by decide),
    Function.iterate_succ_apply, sd 46656 25880 23328 12940 t (by decide),
    Function.iterate_succ_apply, sd 23328 12940 11664 6470 t (by decide),
    Function.iterate_succ_apply, sd 11664 6470 5832 3235 t (by decide), Function.iterate_zero_apply]
  omega

lemma d4833 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 4833) < 8192 * t + 4833 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 4833 24576 14498 t (by decide),
    Function.iterate_succ_apply, sd 24576 14498 12288 7249 t (by decide),
    Function.iterate_succ_apply, sm 12288 7249 36864 21746 t (by decide),
    Function.iterate_succ_apply, sd 36864 21746 18432 10873 t (by decide),
    Function.iterate_succ_apply, sm 18432 10873 55296 32618 t (by decide),
    Function.iterate_succ_apply, sd 55296 32618 27648 16309 t (by decide),
    Function.iterate_succ_apply, sm 27648 16309 82944 48926 t (by decide),
    Function.iterate_succ_apply, sd 82944 48926 41472 24463 t (by decide),
    Function.iterate_succ_apply, sm 41472 24463 124416 73388 t (by decide),
    Function.iterate_succ_apply, sd 124416 73388 62208 36694 t (by decide),
    Function.iterate_succ_apply, sd 62208 36694 31104 18347 t (by decide),
    Function.iterate_succ_apply, sm 31104 18347 93312 55040 t (by decide),
    Function.iterate_succ_apply, sd 93312 55040 46656 27520 t (by decide),
    Function.iterate_succ_apply, sd 46656 27520 23328 13760 t (by decide),
    Function.iterate_succ_apply, sd 23328 13760 11664 6880 t (by decide),
    Function.iterate_succ_apply, sd 11664 6880 5832 3440 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5057 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5057) < 8192 * t + 5057 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5057 24576 15170 t (by decide),
    Function.iterate_succ_apply, sd 24576 15170 12288 7585 t (by decide),
    Function.iterate_succ_apply, sm 12288 7585 36864 22754 t (by decide),
    Function.iterate_succ_apply, sd 36864 22754 18432 11377 t (by decide),
    Function.iterate_succ_apply, sm 18432 11377 55296 34130 t (by decide),
    Function.iterate_succ_apply, sd 55296 34130 27648 17065 t (by decide),
    Function.iterate_succ_apply, sm 27648 17065 82944 51194 t (by decide),
    Function.iterate_succ_apply, sd 82944 51194 41472 25597 t (by decide),
    Function.iterate_succ_apply, sm 41472 25597 124416 76790 t (by decide),
    Function.iterate_succ_apply, sd 124416 76790 62208 38395 t (by decide),
    Function.iterate_succ_apply, sm 62208 38395 186624 115184 t (by decide),
    Function.iterate_succ_apply, sd 186624 115184 93312 57592 t (by decide),
    Function.iterate_succ_apply, sd 93312 57592 46656 28796 t (by decide),
    Function.iterate_succ_apply, sd 46656 28796 23328 14398 t (by decide),
    Function.iterate_succ_apply, sd 23328 14398 11664 7199 t (by decide),
    Function.iterate_succ_apply, sm 11664 7199 34992 21596 t (by decide),
    Function.iterate_succ_apply, sd 34992 21596 17496 10798 t (by decide),
    Function.iterate_succ_apply, sd 17496 10798 8748 5399 t (by decide),
    Function.iterate_succ_apply, sm 8748 5399 26244 16196 t (by decide),
    Function.iterate_succ_apply, sd 26244 16196 13122 8098 t (by decide),
    Function.iterate_succ_apply, sd 13122 8098 6561 4049 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5073 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5073) < 8192 * t + 5073 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5073 24576 15218 t (by decide),
    Function.iterate_succ_apply, sd 24576 15218 12288 7609 t (by decide),
    Function.iterate_succ_apply, sm 12288 7609 36864 22826 t (by decide),
    Function.iterate_succ_apply, sd 36864 22826 18432 11413 t (by decide),
    Function.iterate_succ_apply, sm 18432 11413 55296 34238 t (by decide),
    Function.iterate_succ_apply, sd 55296 34238 27648 17119 t (by decide),
    Function.iterate_succ_apply, sm 27648 17119 82944 51356 t (by decide),
    Function.iterate_succ_apply, sd 82944 51356 41472 25678 t (by decide),
    Function.iterate_succ_apply, sd 41472 25678 20736 12839 t (by decide),
    Function.iterate_succ_apply, sm 20736 12839 62208 38516 t (by decide),
    Function.iterate_succ_apply, sd 62208 38516 31104 19258 t (by decide),
    Function.iterate_succ_apply, sd 31104 19258 15552 9629 t (by decide),
    Function.iterate_succ_apply, sm 15552 9629 46656 28886 t (by decide),
    Function.iterate_succ_apply, sd 46656 28886 23328 14443 t (by decide),
    Function.iterate_succ_apply, sm 23328 14443 69984 43328 t (by decide),
    Function.iterate_succ_apply, sd 69984 43328 34992 21664 t (by decide),
    Function.iterate_succ_apply, sd 34992 21664 17496 10832 t (by decide),
    Function.iterate_succ_apply, sd 17496 10832 8748 5416 t (by decide),
    Function.iterate_succ_apply, sd 8748 5416 4374 2708 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5329 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5329) < 8192 * t + 5329 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5329 24576 15986 t (by decide),
    Function.iterate_succ_apply, sd 24576 15986 12288 7993 t (by decide),
    Function.iterate_succ_apply, sm 12288 7993 36864 23978 t (by decide),
    Function.iterate_succ_apply, sd 36864 23978 18432 11989 t (by decide),
    Function.iterate_succ_apply, sm 18432 11989 55296 35966 t (by decide),
    Function.iterate_succ_apply, sd 55296 35966 27648 17983 t (by decide),
    Function.iterate_succ_apply, sm 27648 17983 82944 53948 t (by decide),
    Function.iterate_succ_apply, sd 82944 53948 41472 26974 t (by decide),
    Function.iterate_succ_apply, sd 41472 26974 20736 13487 t (by decide),
    Function.iterate_succ_apply, sm 20736 13487 62208 40460 t (by decide),
    Function.iterate_succ_apply, sd 62208 40460 31104 20230 t (by decide),
    Function.iterate_succ_apply, sd 31104 20230 15552 10115 t (by decide),
    Function.iterate_succ_apply, sm 15552 10115 46656 30344 t (by decide),
    Function.iterate_succ_apply, sd 46656 30344 23328 15172 t (by decide),
    Function.iterate_succ_apply, sd 23328 15172 11664 7586 t (by decide),
    Function.iterate_succ_apply, sd 11664 7586 5832 3793 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5569 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5569) < 8192 * t + 5569 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5569 24576 16706 t (by decide),
    Function.iterate_succ_apply, sd 24576 16706 12288 8353 t (by decide),
    Function.iterate_succ_apply, sm 12288 8353 36864 25058 t (by decide),
    Function.iterate_succ_apply, sd 36864 25058 18432 12529 t (by decide),
    Function.iterate_succ_apply, sm 18432 12529 55296 37586 t (by decide),
    Function.iterate_succ_apply, sd 55296 37586 27648 18793 t (by decide),
    Function.iterate_succ_apply, sm 27648 18793 82944 56378 t (by decide),
    Function.iterate_succ_apply, sd 82944 56378 41472 28189 t (by decide),
    Function.iterate_succ_apply, sm 41472 28189 124416 84566 t (by decide),
    Function.iterate_succ_apply, sd 124416 84566 62208 42283 t (by decide),
    Function.iterate_succ_apply, sm 62208 42283 186624 126848 t (by decide),
    Function.iterate_succ_apply, sd 186624 126848 93312 63424 t (by decide),
    Function.iterate_succ_apply, sd 93312 63424 46656 31712 t (by decide),
    Function.iterate_succ_apply, sd 46656 31712 23328 15856 t (by decide),
    Function.iterate_succ_apply, sd 23328 15856 11664 7928 t (by decide),
    Function.iterate_succ_apply, sd 11664 7928 5832 3964 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5585 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5585) < 8192 * t + 5585 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5585 24576 16754 t (by decide),
    Function.iterate_succ_apply, sd 24576 16754 12288 8377 t (by decide),
    Function.iterate_succ_apply, sm 12288 8377 36864 25130 t (by decide),
    Function.iterate_succ_apply, sd 36864 25130 18432 12565 t (by decide),
    Function.iterate_succ_apply, sm 18432 12565 55296 37694 t (by decide),
    Function.iterate_succ_apply, sd 55296 37694 27648 18847 t (by decide),
    Function.iterate_succ_apply, sm 27648 18847 82944 56540 t (by decide),
    Function.iterate_succ_apply, sd 82944 56540 41472 28270 t (by decide),
    Function.iterate_succ_apply, sd 41472 28270 20736 14135 t (by decide),
    Function.iterate_succ_apply, sm 20736 14135 62208 42404 t (by decide),
    Function.iterate_succ_apply, sd 62208 42404 31104 21202 t (by decide),
    Function.iterate_succ_apply, sd 31104 21202 15552 10601 t (by decide),
    Function.iterate_succ_apply, sm 15552 10601 46656 31802 t (by decide),
    Function.iterate_succ_apply, sd 46656 31802 23328 15901 t (by decide),
    Function.iterate_succ_apply, sm 23328 15901 69984 47702 t (by decide),
    Function.iterate_succ_apply, sd 69984 47702 34992 23851 t (by decide),
    Function.iterate_succ_apply, sm 34992 23851 104976 71552 t (by decide),
    Function.iterate_succ_apply, sd 104976 71552 52488 35776 t (by decide),
    Function.iterate_succ_apply, sd 52488 35776 26244 17888 t (by decide),
    Function.iterate_succ_apply, sd 26244 17888 13122 8944 t (by decide),
    Function.iterate_succ_apply, sd 13122 8944 6561 4472 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5601 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5601) < 8192 * t + 5601 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5601 24576 16802 t (by decide),
    Function.iterate_succ_apply, sd 24576 16802 12288 8401 t (by decide),
    Function.iterate_succ_apply, sm 12288 8401 36864 25202 t (by decide),
    Function.iterate_succ_apply, sd 36864 25202 18432 12601 t (by decide),
    Function.iterate_succ_apply, sm 18432 12601 55296 37802 t (by decide),
    Function.iterate_succ_apply, sd 55296 37802 27648 18901 t (by decide),
    Function.iterate_succ_apply, sm 27648 18901 82944 56702 t (by decide),
    Function.iterate_succ_apply, sd 82944 56702 41472 28351 t (by decide),
    Function.iterate_succ_apply, sm 41472 28351 124416 85052 t (by decide),
    Function.iterate_succ_apply, sd 124416 85052 62208 42526 t (by decide),
    Function.iterate_succ_apply, sd 62208 42526 31104 21263 t (by decide),
    Function.iterate_succ_apply, sm 31104 21263 93312 63788 t (by decide),
    Function.iterate_succ_apply, sd 93312 63788 46656 31894 t (by decide),
    Function.iterate_succ_apply, sd 46656 31894 23328 15947 t (by decide),
    Function.iterate_succ_apply, sm 23328 15947 69984 47840 t (by decide),
    Function.iterate_succ_apply, sd 69984 47840 34992 23920 t (by decide),
    Function.iterate_succ_apply, sd 34992 23920 17496 11960 t (by decide),
    Function.iterate_succ_apply, sd 17496 11960 8748 5980 t (by decide),
    Function.iterate_succ_apply, sd 8748 5980 4374 2990 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5605 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5605) < 8192 * t + 5605 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5605 24576 16814 t (by decide),
    Function.iterate_succ_apply, sd 24576 16814 12288 8407 t (by decide),
    Function.iterate_succ_apply, sm 12288 8407 36864 25220 t (by decide),
    Function.iterate_succ_apply, sd 36864 25220 18432 12610 t (by decide),
    Function.iterate_succ_apply, sd 18432 12610 9216 6305 t (by decide),
    Function.iterate_succ_apply, sm 9216 6305 27648 18914 t (by decide),
    Function.iterate_succ_apply, sd 27648 18914 13824 9457 t (by decide),
    Function.iterate_succ_apply, sm 13824 9457 41472 28370 t (by decide),
    Function.iterate_succ_apply, sd 41472 28370 20736 14185 t (by decide),
    Function.iterate_succ_apply, sm 20736 14185 62208 42554 t (by decide),
    Function.iterate_succ_apply, sd 62208 42554 31104 21277 t (by decide),
    Function.iterate_succ_apply, sm 31104 21277 93312 63830 t (by decide),
    Function.iterate_succ_apply, sd 93312 63830 46656 31915 t (by decide),
    Function.iterate_succ_apply, sm 46656 31915 139968 95744 t (by decide),
    Function.iterate_succ_apply, sd 139968 95744 69984 47872 t (by decide),
    Function.iterate_succ_apply, sd 69984 47872 34992 23936 t (by decide),
    Function.iterate_succ_apply, sd 34992 23936 17496 11968 t (by decide),
    Function.iterate_succ_apply, sd 17496 11968 8748 5984 t (by decide),
    Function.iterate_succ_apply, sd 8748 5984 4374 2992 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5841 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5841) < 8192 * t + 5841 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5841 24576 17522 t (by decide),
    Function.iterate_succ_apply, sd 24576 17522 12288 8761 t (by decide),
    Function.iterate_succ_apply, sm 12288 8761 36864 26282 t (by decide),
    Function.iterate_succ_apply, sd 36864 26282 18432 13141 t (by decide),
    Function.iterate_succ_apply, sm 18432 13141 55296 39422 t (by decide),
    Function.iterate_succ_apply, sd 55296 39422 27648 19711 t (by decide),
    Function.iterate_succ_apply, sm 27648 19711 82944 59132 t (by decide),
    Function.iterate_succ_apply, sd 82944 59132 41472 29566 t (by decide),
    Function.iterate_succ_apply, sd 41472 29566 20736 14783 t (by decide),
    Function.iterate_succ_apply, sm 20736 14783 62208 44348 t (by decide),
    Function.iterate_succ_apply, sd 62208 44348 31104 22174 t (by decide),
    Function.iterate_succ_apply, sd 31104 22174 15552 11087 t (by decide),
    Function.iterate_succ_apply, sm 15552 11087 46656 33260 t (by decide),
    Function.iterate_succ_apply, sd 46656 33260 23328 16630 t (by decide),
    Function.iterate_succ_apply, sd 23328 16630 11664 8315 t (by decide),
    Function.iterate_succ_apply, sm 11664 8315 34992 24944 t (by decide),
    Function.iterate_succ_apply, sd 34992 24944 17496 12472 t (by decide),
    Function.iterate_succ_apply, sd 17496 12472 8748 6236 t (by decide),
    Function.iterate_succ_apply, sd 8748 6236 4374 3118 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5857 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5857) < 8192 * t + 5857 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5857 24576 17570 t (by decide),
    Function.iterate_succ_apply, sd 24576 17570 12288 8785 t (by decide),
    Function.iterate_succ_apply, sm 12288 8785 36864 26354 t (by decide),
    Function.iterate_succ_apply, sd 36864 26354 18432 13177 t (by decide),
    Function.iterate_succ_apply, sm 18432 13177 55296 39530 t (by decide),
    Function.iterate_succ_apply, sd 55296 39530 27648 19765 t (by decide),
    Function.iterate_succ_apply, sm 27648 19765 82944 59294 t (by decide),
    Function.iterate_succ_apply, sd 82944 59294 41472 29647 t (by decide),
    Function.iterate_succ_apply, sm 41472 29647 124416 88940 t (by decide),
    Function.iterate_succ_apply, sd 124416 88940 62208 44470 t (by decide),
    Function.iterate_succ_apply, sd 62208 44470 31104 22235 t (by decide),
    Function.iterate_succ_apply, sm 31104 22235 93312 66704 t (by decide),
    Function.iterate_succ_apply, sd 93312 66704 46656 33352 t (by decide),
    Function.iterate_succ_apply, sd 46656 33352 23328 16676 t (by decide),
    Function.iterate_succ_apply, sd 23328 16676 11664 8338 t (by decide),
    Function.iterate_succ_apply, sd 11664 8338 5832 4169 t (by decide), Function.iterate_zero_apply]
  omega

lemma d5861 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 5861) < 8192 * t + 5861 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 5861 24576 17582 t (by decide),
    Function.iterate_succ_apply, sd 24576 17582 12288 8791 t (by decide),
    Function.iterate_succ_apply, sm 12288 8791 36864 26372 t (by decide),
    Function.iterate_succ_apply, sd 36864 26372 18432 13186 t (by decide),
    Function.iterate_succ_apply, sd 18432 13186 9216 6593 t (by decide),
    Function.iterate_succ_apply, sm 9216 6593 27648 19778 t (by decide),
    Function.iterate_succ_apply, sd 27648 19778 13824 9889 t (by decide),
    Function.iterate_succ_apply, sm 13824 9889 41472 29666 t (by decide),
    Function.iterate_succ_apply, sd 41472 29666 20736 14833 t (by decide),
    Function.iterate_succ_apply, sm 20736 14833 62208 44498 t (by decide),
    Function.iterate_succ_apply, sd 62208 44498 31104 22249 t (by decide),
    Function.iterate_succ_apply, sm 31104 22249 93312 66746 t (by decide),
    Function.iterate_succ_apply, sd 93312 66746 46656 33373 t (by decide),
    Function.iterate_succ_apply, sm 46656 33373 139968 100118 t (by decide),
    Function.iterate_succ_apply, sd 139968 100118 69984 50059 t (by decide),
    Function.iterate_succ_apply, sm 69984 50059 209952 150176 t (by decide),
    Function.iterate_succ_apply, sd 209952 150176 104976 75088 t (by decide),
    Function.iterate_succ_apply, sd 104976 75088 52488 37544 t (by decide),
    Function.iterate_succ_apply, sd 52488 37544 26244 18772 t (by decide),
    Function.iterate_succ_apply, sd 26244 18772 13122 9386 t (by decide),
    Function.iterate_succ_apply, sd 13122 9386 6561 4693 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6097 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6097) < 8192 * t + 6097 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6097 24576 18290 t (by decide),
    Function.iterate_succ_apply, sd 24576 18290 12288 9145 t (by decide),
    Function.iterate_succ_apply, sm 12288 9145 36864 27434 t (by decide),
    Function.iterate_succ_apply, sd 36864 27434 18432 13717 t (by decide),
    Function.iterate_succ_apply, sm 18432 13717 55296 41150 t (by decide),
    Function.iterate_succ_apply, sd 55296 41150 27648 20575 t (by decide),
    Function.iterate_succ_apply, sm 27648 20575 82944 61724 t (by decide),
    Function.iterate_succ_apply, sd 82944 61724 41472 30862 t (by decide),
    Function.iterate_succ_apply, sd 41472 30862 20736 15431 t (by decide),
    Function.iterate_succ_apply, sm 20736 15431 62208 46292 t (by decide),
    Function.iterate_succ_apply, sd 62208 46292 31104 23146 t (by decide),
    Function.iterate_succ_apply, sd 31104 23146 15552 11573 t (by decide),
    Function.iterate_succ_apply, sm 15552 11573 46656 34718 t (by decide),
    Function.iterate_succ_apply, sd 46656 34718 23328 17359 t (by decide),
    Function.iterate_succ_apply, sm 23328 17359 69984 52076 t (by decide),
    Function.iterate_succ_apply, sd 69984 52076 34992 26038 t (by decide),
    Function.iterate_succ_apply, sd 34992 26038 17496 13019 t (by decide),
    Function.iterate_succ_apply, sm 17496 13019 52488 39056 t (by decide),
    Function.iterate_succ_apply, sd 52488 39056 26244 19528 t (by decide),
    Function.iterate_succ_apply, sd 26244 19528 13122 9764 t (by decide),
    Function.iterate_succ_apply, sd 13122 9764 6561 4882 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6113 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6113) < 8192 * t + 6113 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6113 24576 18338 t (by decide),
    Function.iterate_succ_apply, sd 24576 18338 12288 9169 t (by decide),
    Function.iterate_succ_apply, sm 12288 9169 36864 27506 t (by decide),
    Function.iterate_succ_apply, sd 36864 27506 18432 13753 t (by decide),
    Function.iterate_succ_apply, sm 18432 13753 55296 41258 t (by decide),
    Function.iterate_succ_apply, sd 55296 41258 27648 20629 t (by decide),
    Function.iterate_succ_apply, sm 27648 20629 82944 61886 t (by decide),
    Function.iterate_succ_apply, sd 82944 61886 41472 30943 t (by decide),
    Function.iterate_succ_apply, sm 41472 30943 124416 92828 t (by decide),
    Function.iterate_succ_apply, sd 124416 92828 62208 46414 t (by decide),
    Function.iterate_succ_apply, sd 62208 46414 31104 23207 t (by decide),
    Function.iterate_succ_apply, sm 31104 23207 93312 69620 t (by decide),
    Function.iterate_succ_apply, sd 93312 69620 46656 34810 t (by decide),
    Function.iterate_succ_apply, sd 46656 34810 23328 17405 t (by decide),
    Function.iterate_succ_apply, sm 23328 17405 69984 52214 t (by decide),
    Function.iterate_succ_apply, sd 69984 52214 34992 26107 t (by decide),
    Function.iterate_succ_apply, sm 34992 26107 104976 78320 t (by decide),
    Function.iterate_succ_apply, sd 104976 78320 52488 39160 t (by decide),
    Function.iterate_succ_apply, sd 52488 39160 26244 19580 t (by decide),
    Function.iterate_succ_apply, sd 26244 19580 13122 9790 t (by decide),
    Function.iterate_succ_apply, sd 13122 9790 6561 4895 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6117 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6117) < 8192 * t + 6117 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6117 24576 18350 t (by decide),
    Function.iterate_succ_apply, sd 24576 18350 12288 9175 t (by decide),
    Function.iterate_succ_apply, sm 12288 9175 36864 27524 t (by decide),
    Function.iterate_succ_apply, sd 36864 27524 18432 13762 t (by decide),
    Function.iterate_succ_apply, sd 18432 13762 9216 6881 t (by decide),
    Function.iterate_succ_apply, sm 9216 6881 27648 20642 t (by decide),
    Function.iterate_succ_apply, sd 27648 20642 13824 10321 t (by decide),
    Function.iterate_succ_apply, sm 13824 10321 41472 30962 t (by decide),
    Function.iterate_succ_apply, sd 41472 30962 20736 15481 t (by decide),
    Function.iterate_succ_apply, sm 20736 15481 62208 46442 t (by decide),
    Function.iterate_succ_apply, sd 62208 46442 31104 23221 t (by decide),
    Function.iterate_succ_apply, sm 31104 23221 93312 69662 t (by decide),
    Function.iterate_succ_apply, sd 93312 69662 46656 34831 t (by decide),
    Function.iterate_succ_apply, sm 46656 34831 139968 104492 t (by decide),
    Function.iterate_succ_apply, sd 139968 104492 69984 52246 t (by decide),
    Function.iterate_succ_apply, sd 69984 52246 34992 26123 t (by decide),
    Function.iterate_succ_apply, sm 34992 26123 104976 78368 t (by decide),
    Function.iterate_succ_apply, sd 104976 78368 52488 39184 t (by decide),
    Function.iterate_succ_apply, sd 52488 39184 26244 19592 t (by decide),
    Function.iterate_succ_apply, sd 26244 19592 13122 9796 t (by decide),
    Function.iterate_succ_apply, sd 13122 9796 6561 4898 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6337 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6337) < 8192 * t + 6337 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6337 24576 19010 t (by decide),
    Function.iterate_succ_apply, sd 24576 19010 12288 9505 t (by decide),
    Function.iterate_succ_apply, sm 12288 9505 36864 28514 t (by decide),
    Function.iterate_succ_apply, sd 36864 28514 18432 14257 t (by decide),
    Function.iterate_succ_apply, sm 18432 14257 55296 42770 t (by decide),
    Function.iterate_succ_apply, sd 55296 42770 27648 21385 t (by decide),
    Function.iterate_succ_apply, sm 27648 21385 82944 64154 t (by decide),
    Function.iterate_succ_apply, sd 82944 64154 41472 32077 t (by decide),
    Function.iterate_succ_apply, sm 41472 32077 124416 96230 t (by decide),
    Function.iterate_succ_apply, sd 124416 96230 62208 48115 t (by decide),
    Function.iterate_succ_apply, sm 62208 48115 186624 144344 t (by decide),
    Function.iterate_succ_apply, sd 186624 144344 93312 72172 t (by decide),
    Function.iterate_succ_apply, sd 93312 72172 46656 36086 t (by decide),
    Function.iterate_succ_apply, sd 46656 36086 23328 18043 t (by decide),
    Function.iterate_succ_apply, sm 23328 18043 69984 54128 t (by decide),
    Function.iterate_succ_apply, sd 69984 54128 34992 27064 t (by decide),
    Function.iterate_succ_apply, sd 34992 27064 17496 13532 t (by decide),
    Function.iterate_succ_apply, sd 17496 13532 8748 6766 t (by decide),
    Function.iterate_succ_apply, sd 8748 6766 4374 3383 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6353 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6353) < 8192 * t + 6353 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6353 24576 19058 t (by decide),
    Function.iterate_succ_apply, sd 24576 19058 12288 9529 t (by decide),
    Function.iterate_succ_apply, sm 12288 9529 36864 28586 t (by decide),
    Function.iterate_succ_apply, sd 36864 28586 18432 14293 t (by decide),
    Function.iterate_succ_apply, sm 18432 14293 55296 42878 t (by decide),
    Function.iterate_succ_apply, sd 55296 42878 27648 21439 t (by decide),
    Function.iterate_succ_apply, sm 27648 21439 82944 64316 t (by decide),
    Function.iterate_succ_apply, sd 82944 64316 41472 32158 t (by decide),
    Function.iterate_succ_apply, sd 41472 32158 20736 16079 t (by decide),
    Function.iterate_succ_apply, sm 20736 16079 62208 48236 t (by decide),
    Function.iterate_succ_apply, sd 62208 48236 31104 24118 t (by decide),
    Function.iterate_succ_apply, sd 31104 24118 15552 12059 t (by decide),
    Function.iterate_succ_apply, sm 15552 12059 46656 36176 t (by decide),
    Function.iterate_succ_apply, sd 46656 36176 23328 18088 t (by decide),
    Function.iterate_succ_apply, sd 23328 18088 11664 9044 t (by decide),
    Function.iterate_succ_apply, sd 11664 9044 5832 4522 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6369 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6369) < 8192 * t + 6369 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6369 24576 19106 t (by decide),
    Function.iterate_succ_apply, sd 24576 19106 12288 9553 t (by decide),
    Function.iterate_succ_apply, sm 12288 9553 36864 28658 t (by decide),
    Function.iterate_succ_apply, sd 36864 28658 18432 14329 t (by decide),
    Function.iterate_succ_apply, sm 18432 14329 55296 42986 t (by decide),
    Function.iterate_succ_apply, sd 55296 42986 27648 21493 t (by decide),
    Function.iterate_succ_apply, sm 27648 21493 82944 64478 t (by decide),
    Function.iterate_succ_apply, sd 82944 64478 41472 32239 t (by decide),
    Function.iterate_succ_apply, sm 41472 32239 124416 96716 t (by decide),
    Function.iterate_succ_apply, sd 124416 96716 62208 48358 t (by decide),
    Function.iterate_succ_apply, sd 62208 48358 31104 24179 t (by decide),
    Function.iterate_succ_apply, sm 31104 24179 93312 72536 t (by decide),
    Function.iterate_succ_apply, sd 93312 72536 46656 36268 t (by decide),
    Function.iterate_succ_apply, sd 46656 36268 23328 18134 t (by decide),
    Function.iterate_succ_apply, sd 23328 18134 11664 9067 t (by decide),
    Function.iterate_succ_apply, sm 11664 9067 34992 27200 t (by decide),
    Function.iterate_succ_apply, sd 34992 27200 17496 13600 t (by decide),
    Function.iterate_succ_apply, sd 17496 13600 8748 6800 t (by decide),
    Function.iterate_succ_apply, sd 8748 6800 4374 3400 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6593 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6593) < 8192 * t + 6593 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6593 24576 19778 t (by decide),
    Function.iterate_succ_apply, sd 24576 19778 12288 9889 t (by decide),
    Function.iterate_succ_apply, sm 12288 9889 36864 29666 t (by decide),
    Function.iterate_succ_apply, sd 36864 29666 18432 14833 t (by decide),
    Function.iterate_succ_apply, sm 18432 14833 55296 44498 t (by decide),
    Function.iterate_succ_apply, sd 55296 44498 27648 22249 t (by decide),
    Function.iterate_succ_apply, sm 27648 22249 82944 66746 t (by decide),
    Function.iterate_succ_apply, sd 82944 66746 41472 33373 t (by decide),
    Function.iterate_succ_apply, sm 41472 33373 124416 100118 t (by decide),
    Function.iterate_succ_apply, sd 124416 100118 62208 50059 t (by decide),
    Function.iterate_succ_apply, sm 62208 50059 186624 150176 t (by decide),
    Function.iterate_succ_apply, sd 186624 150176 93312 75088 t (by decide),
    Function.iterate_succ_apply, sd 93312 75088 46656 37544 t (by decide),
    Function.iterate_succ_apply, sd 46656 37544 23328 18772 t (by decide),
    Function.iterate_succ_apply, sd 23328 18772 11664 9386 t (by decide),
    Function.iterate_succ_apply, sd 11664 9386 5832 4693 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6625 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6625) < 8192 * t + 6625 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6625 24576 19874 t (by decide),
    Function.iterate_succ_apply, sd 24576 19874 12288 9937 t (by decide),
    Function.iterate_succ_apply, sm 12288 9937 36864 29810 t (by decide),
    Function.iterate_succ_apply, sd 36864 29810 18432 14905 t (by decide),
    Function.iterate_succ_apply, sm 18432 14905 55296 44714 t (by decide),
    Function.iterate_succ_apply, sd 55296 44714 27648 22357 t (by decide),
    Function.iterate_succ_apply, sm 27648 22357 82944 67070 t (by decide),
    Function.iterate_succ_apply, sd 82944 67070 41472 33535 t (by decide),
    Function.iterate_succ_apply, sm 41472 33535 124416 100604 t (by decide),
    Function.iterate_succ_apply, sd 124416 100604 62208 50302 t (by decide),
    Function.iterate_succ_apply, sd 62208 50302 31104 25151 t (by decide),
    Function.iterate_succ_apply, sm 31104 25151 93312 75452 t (by decide),
    Function.iterate_succ_apply, sd 93312 75452 46656 37726 t (by decide),
    Function.iterate_succ_apply, sd 46656 37726 23328 18863 t (by decide),
    Function.iterate_succ_apply, sm 23328 18863 69984 56588 t (by decide),
    Function.iterate_succ_apply, sd 69984 56588 34992 28294 t (by decide),
    Function.iterate_succ_apply, sd 34992 28294 17496 14147 t (by decide),
    Function.iterate_succ_apply, sm 17496 14147 52488 42440 t (by decide),
    Function.iterate_succ_apply, sd 52488 42440 26244 21220 t (by decide),
    Function.iterate_succ_apply, sd 26244 21220 13122 10610 t (by decide),
    Function.iterate_succ_apply, sd 13122 10610 6561 5305 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6629 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6629) < 8192 * t + 6629 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6629 24576 19886 t (by decide),
    Function.iterate_succ_apply, sd 24576 19886 12288 9943 t (by decide),
    Function.iterate_succ_apply, sm 12288 9943 36864 29828 t (by decide),
    Function.iterate_succ_apply, sd 36864 29828 18432 14914 t (by decide),
    Function.iterate_succ_apply, sd 18432 14914 9216 7457 t (by decide),
    Function.iterate_succ_apply, sm 9216 7457 27648 22370 t (by decide),
    Function.iterate_succ_apply, sd 27648 22370 13824 11185 t (by decide),
    Function.iterate_succ_apply, sm 13824 11185 41472 33554 t (by decide),
    Function.iterate_succ_apply, sd 41472 33554 20736 16777 t (by decide),
    Function.iterate_succ_apply, sm 20736 16777 62208 50330 t (by decide),
    Function.iterate_succ_apply, sd 62208 50330 31104 25165 t (by decide),
    Function.iterate_succ_apply, sm 31104 25165 93312 75494 t (by decide),
    Function.iterate_succ_apply, sd 93312 75494 46656 37747 t (by decide),
    Function.iterate_succ_apply, sm 46656 37747 139968 113240 t (by decide),
    Function.iterate_succ_apply, sd 139968 113240 69984 56620 t (by decide),
    Function.iterate_succ_apply, sd 69984 56620 34992 28310 t (by decide),
    Function.iterate_succ_apply, sd 34992 28310 17496 14155 t (by decide),
    Function.iterate_succ_apply, sm 17496 14155 52488 42464 t (by decide),
    Function.iterate_succ_apply, sd 52488 42464 26244 21232 t (by decide),
    Function.iterate_succ_apply, sd 26244 21232 13122 10616 t (by decide),
    Function.iterate_succ_apply, sd 13122 10616 6561 5308 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6865 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6865) < 8192 * t + 6865 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6865 24576 20594 t (by decide),
    Function.iterate_succ_apply, sd 24576 20594 12288 10297 t (by decide),
    Function.iterate_succ_apply, sm 12288 10297 36864 30890 t (by decide),
    Function.iterate_succ_apply, sd 36864 30890 18432 15445 t (by decide),
    Function.iterate_succ_apply, sm 18432 15445 55296 46334 t (by decide),
    Function.iterate_succ_apply, sd 55296 46334 27648 23167 t (by decide),
    Function.iterate_succ_apply, sm 27648 23167 82944 69500 t (by decide),
    Function.iterate_succ_apply, sd 82944 69500 41472 34750 t (by decide),
    Function.iterate_succ_apply, sd 41472 34750 20736 17375 t (by decide),
    Function.iterate_succ_apply, sm 20736 17375 62208 52124 t (by decide),
    Function.iterate_succ_apply, sd 62208 52124 31104 26062 t (by decide),
    Function.iterate_succ_apply, sd 31104 26062 15552 13031 t (by decide),
    Function.iterate_succ_apply, sm 15552 13031 46656 39092 t (by decide),
    Function.iterate_succ_apply, sd 46656 39092 23328 19546 t (by decide),
    Function.iterate_succ_apply, sd 23328 19546 11664 9773 t (by decide),
    Function.iterate_succ_apply, sm 11664 9773 34992 29318 t (by decide),
    Function.iterate_succ_apply, sd 34992 29318 17496 14659 t (by decide),
    Function.iterate_succ_apply, sm 17496 14659 52488 43976 t (by decide),
    Function.iterate_succ_apply, sd 52488 43976 26244 21988 t (by decide),
    Function.iterate_succ_apply, sd 26244 21988 13122 10994 t (by decide),
    Function.iterate_succ_apply, sd 13122 10994 6561 5497 t (by decide), Function.iterate_zero_apply]
  omega

lemma d6881 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 6881) < 8192 * t + 6881 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 6881 24576 20642 t (by decide),
    Function.iterate_succ_apply, sd 24576 20642 12288 10321 t (by decide),
    Function.iterate_succ_apply, sm 12288 10321 36864 30962 t (by decide),
    Function.iterate_succ_apply, sd 36864 30962 18432 15481 t (by decide),
    Function.iterate_succ_apply, sm 18432 15481 55296 46442 t (by decide),
    Function.iterate_succ_apply, sd 55296 46442 27648 23221 t (by decide),
    Function.iterate_succ_apply, sm 27648 23221 82944 69662 t (by decide),
    Function.iterate_succ_apply, sd 82944 69662 41472 34831 t (by decide),
    Function.iterate_succ_apply, sm 41472 34831 124416 104492 t (by decide),
    Function.iterate_succ_apply, sd 124416 104492 62208 52246 t (by decide),
    Function.iterate_succ_apply, sd 62208 52246 31104 26123 t (by decide),
    Function.iterate_succ_apply, sm 31104 26123 93312 78368 t (by decide),
    Function.iterate_succ_apply, sd 93312 78368 46656 39184 t (by decide),
    Function.iterate_succ_apply, sd 46656 39184 23328 19592 t (by decide),
    Function.iterate_succ_apply, sd 23328 19592 11664 9796 t (by decide),
    Function.iterate_succ_apply, sd 11664 9796 5832 4898 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7105 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7105) < 8192 * t + 7105 := by
  refine ⟨19, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7105 24576 21314 t (by decide),
    Function.iterate_succ_apply, sd 24576 21314 12288 10657 t (by decide),
    Function.iterate_succ_apply, sm 12288 10657 36864 31970 t (by decide),
    Function.iterate_succ_apply, sd 36864 31970 18432 15985 t (by decide),
    Function.iterate_succ_apply, sm 18432 15985 55296 47954 t (by decide),
    Function.iterate_succ_apply, sd 55296 47954 27648 23977 t (by decide),
    Function.iterate_succ_apply, sm 27648 23977 82944 71930 t (by decide),
    Function.iterate_succ_apply, sd 82944 71930 41472 35965 t (by decide),
    Function.iterate_succ_apply, sm 41472 35965 124416 107894 t (by decide),
    Function.iterate_succ_apply, sd 124416 107894 62208 53947 t (by decide),
    Function.iterate_succ_apply, sm 62208 53947 186624 161840 t (by decide),
    Function.iterate_succ_apply, sd 186624 161840 93312 80920 t (by decide),
    Function.iterate_succ_apply, sd 93312 80920 46656 40460 t (by decide),
    Function.iterate_succ_apply, sd 46656 40460 23328 20230 t (by decide),
    Function.iterate_succ_apply, sd 23328 20230 11664 10115 t (by decide),
    Function.iterate_succ_apply, sm 11664 10115 34992 30344 t (by decide),
    Function.iterate_succ_apply, sd 34992 30344 17496 15172 t (by decide),
    Function.iterate_succ_apply, sd 17496 15172 8748 7586 t (by decide),
    Function.iterate_succ_apply, sd 8748 7586 4374 3793 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7121 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7121) < 8192 * t + 7121 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7121 24576 21362 t (by decide),
    Function.iterate_succ_apply, sd 24576 21362 12288 10681 t (by decide),
    Function.iterate_succ_apply, sm 12288 10681 36864 32042 t (by decide),
    Function.iterate_succ_apply, sd 36864 32042 18432 16021 t (by decide),
    Function.iterate_succ_apply, sm 18432 16021 55296 48062 t (by decide),
    Function.iterate_succ_apply, sd 55296 48062 27648 24031 t (by decide),
    Function.iterate_succ_apply, sm 27648 24031 82944 72092 t (by decide),
    Function.iterate_succ_apply, sd 82944 72092 41472 36046 t (by decide),
    Function.iterate_succ_apply, sd 41472 36046 20736 18023 t (by decide),
    Function.iterate_succ_apply, sm 20736 18023 62208 54068 t (by decide),
    Function.iterate_succ_apply, sd 62208 54068 31104 27034 t (by decide),
    Function.iterate_succ_apply, sd 31104 27034 15552 13517 t (by decide),
    Function.iterate_succ_apply, sm 15552 13517 46656 40550 t (by decide),
    Function.iterate_succ_apply, sd 46656 40550 23328 20275 t (by decide),
    Function.iterate_succ_apply, sm 23328 20275 69984 60824 t (by decide),
    Function.iterate_succ_apply, sd 69984 60824 34992 30412 t (by decide),
    Function.iterate_succ_apply, sd 34992 30412 17496 15206 t (by decide),
    Function.iterate_succ_apply, sd 17496 15206 8748 7603 t (by decide),
    Function.iterate_succ_apply, sm 8748 7603 26244 22808 t (by decide),
    Function.iterate_succ_apply, sd 26244 22808 13122 11404 t (by decide),
    Function.iterate_succ_apply, sd 13122 11404 6561 5702 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7377 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7377) < 8192 * t + 7377 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7377 24576 22130 t (by decide),
    Function.iterate_succ_apply, sd 24576 22130 12288 11065 t (by decide),
    Function.iterate_succ_apply, sm 12288 11065 36864 33194 t (by decide),
    Function.iterate_succ_apply, sd 36864 33194 18432 16597 t (by decide),
    Function.iterate_succ_apply, sm 18432 16597 55296 49790 t (by decide),
    Function.iterate_succ_apply, sd 55296 49790 27648 24895 t (by decide),
    Function.iterate_succ_apply, sm 27648 24895 82944 74684 t (by decide),
    Function.iterate_succ_apply, sd 82944 74684 41472 37342 t (by decide),
    Function.iterate_succ_apply, sd 41472 37342 20736 18671 t (by decide),
    Function.iterate_succ_apply, sm 20736 18671 62208 56012 t (by decide),
    Function.iterate_succ_apply, sd 62208 56012 31104 28006 t (by decide),
    Function.iterate_succ_apply, sd 31104 28006 15552 14003 t (by decide),
    Function.iterate_succ_apply, sm 15552 14003 46656 42008 t (by decide),
    Function.iterate_succ_apply, sd 46656 42008 23328 21004 t (by decide),
    Function.iterate_succ_apply, sd 23328 21004 11664 10502 t (by decide),
    Function.iterate_succ_apply, sd 11664 10502 5832 5251 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7393 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7393) < 8192 * t + 7393 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7393 24576 22178 t (by decide),
    Function.iterate_succ_apply, sd 24576 22178 12288 11089 t (by decide),
    Function.iterate_succ_apply, sm 12288 11089 36864 33266 t (by decide),
    Function.iterate_succ_apply, sd 36864 33266 18432 16633 t (by decide),
    Function.iterate_succ_apply, sm 18432 16633 55296 49898 t (by decide),
    Function.iterate_succ_apply, sd 55296 49898 27648 24949 t (by decide),
    Function.iterate_succ_apply, sm 27648 24949 82944 74846 t (by decide),
    Function.iterate_succ_apply, sd 82944 74846 41472 37423 t (by decide),
    Function.iterate_succ_apply, sm 41472 37423 124416 112268 t (by decide),
    Function.iterate_succ_apply, sd 124416 112268 62208 56134 t (by decide),
    Function.iterate_succ_apply, sd 62208 56134 31104 28067 t (by decide),
    Function.iterate_succ_apply, sm 31104 28067 93312 84200 t (by decide),
    Function.iterate_succ_apply, sd 93312 84200 46656 42100 t (by decide),
    Function.iterate_succ_apply, sd 46656 42100 23328 21050 t (by decide),
    Function.iterate_succ_apply, sd 23328 21050 11664 10525 t (by decide),
    Function.iterate_succ_apply, sm 11664 10525 34992 31574 t (by decide),
    Function.iterate_succ_apply, sd 34992 31574 17496 15787 t (by decide),
    Function.iterate_succ_apply, sm 17496 15787 52488 47360 t (by decide),
    Function.iterate_succ_apply, sd 52488 47360 26244 23680 t (by decide),
    Function.iterate_succ_apply, sd 26244 23680 13122 11840 t (by decide),
    Function.iterate_succ_apply, sd 13122 11840 6561 5920 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7617 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7617) < 8192 * t + 7617 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7617 24576 22850 t (by decide),
    Function.iterate_succ_apply, sd 24576 22850 12288 11425 t (by decide),
    Function.iterate_succ_apply, sm 12288 11425 36864 34274 t (by decide),
    Function.iterate_succ_apply, sd 36864 34274 18432 17137 t (by decide),
    Function.iterate_succ_apply, sm 18432 17137 55296 51410 t (by decide),
    Function.iterate_succ_apply, sd 55296 51410 27648 25705 t (by decide),
    Function.iterate_succ_apply, sm 27648 25705 82944 77114 t (by decide),
    Function.iterate_succ_apply, sd 82944 77114 41472 38557 t (by decide),
    Function.iterate_succ_apply, sm 41472 38557 124416 115670 t (by decide),
    Function.iterate_succ_apply, sd 124416 115670 62208 57835 t (by decide),
    Function.iterate_succ_apply, sm 62208 57835 186624 173504 t (by decide),
    Function.iterate_succ_apply, sd 186624 173504 93312 86752 t (by decide),
    Function.iterate_succ_apply, sd 93312 86752 46656 43376 t (by decide),
    Function.iterate_succ_apply, sd 46656 43376 23328 21688 t (by decide),
    Function.iterate_succ_apply, sd 23328 21688 11664 10844 t (by decide),
    Function.iterate_succ_apply, sd 11664 10844 5832 5422 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7649 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7649) < 8192 * t + 7649 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7649 24576 22946 t (by decide),
    Function.iterate_succ_apply, sd 24576 22946 12288 11473 t (by decide),
    Function.iterate_succ_apply, sm 12288 11473 36864 34418 t (by decide),
    Function.iterate_succ_apply, sd 36864 34418 18432 17209 t (by decide),
    Function.iterate_succ_apply, sm 18432 17209 55296 51626 t (by decide),
    Function.iterate_succ_apply, sd 55296 51626 27648 25813 t (by decide),
    Function.iterate_succ_apply, sm 27648 25813 82944 77438 t (by decide),
    Function.iterate_succ_apply, sd 82944 77438 41472 38719 t (by decide),
    Function.iterate_succ_apply, sm 41472 38719 124416 116156 t (by decide),
    Function.iterate_succ_apply, sd 124416 116156 62208 58078 t (by decide),
    Function.iterate_succ_apply, sd 62208 58078 31104 29039 t (by decide),
    Function.iterate_succ_apply, sm 31104 29039 93312 87116 t (by decide),
    Function.iterate_succ_apply, sd 93312 87116 46656 43558 t (by decide),
    Function.iterate_succ_apply, sd 46656 43558 23328 21779 t (by decide),
    Function.iterate_succ_apply, sm 23328 21779 69984 65336 t (by decide),
    Function.iterate_succ_apply, sd 69984 65336 34992 32668 t (by decide),
    Function.iterate_succ_apply, sd 34992 32668 17496 16334 t (by decide),
    Function.iterate_succ_apply, sd 17496 16334 8748 8167 t (by decide),
    Function.iterate_succ_apply, sm 8748 8167 26244 24500 t (by decide),
    Function.iterate_succ_apply, sd 26244 24500 13122 12250 t (by decide),
    Function.iterate_succ_apply, sd 13122 12250 6561 6125 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7653 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7653) < 8192 * t + 7653 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7653 24576 22958 t (by decide),
    Function.iterate_succ_apply, sd 24576 22958 12288 11479 t (by decide),
    Function.iterate_succ_apply, sm 12288 11479 36864 34436 t (by decide),
    Function.iterate_succ_apply, sd 36864 34436 18432 17218 t (by decide),
    Function.iterate_succ_apply, sd 18432 17218 9216 8609 t (by decide),
    Function.iterate_succ_apply, sm 9216 8609 27648 25826 t (by decide),
    Function.iterate_succ_apply, sd 27648 25826 13824 12913 t (by decide),
    Function.iterate_succ_apply, sm 13824 12913 41472 38738 t (by decide),
    Function.iterate_succ_apply, sd 41472 38738 20736 19369 t (by decide),
    Function.iterate_succ_apply, sm 20736 19369 62208 58106 t (by decide),
    Function.iterate_succ_apply, sd 62208 58106 31104 29053 t (by decide),
    Function.iterate_succ_apply, sm 31104 29053 93312 87158 t (by decide),
    Function.iterate_succ_apply, sd 93312 87158 46656 43579 t (by decide),
    Function.iterate_succ_apply, sm 46656 43579 139968 130736 t (by decide),
    Function.iterate_succ_apply, sd 139968 130736 69984 65368 t (by decide),
    Function.iterate_succ_apply, sd 69984 65368 34992 32684 t (by decide),
    Function.iterate_succ_apply, sd 34992 32684 17496 16342 t (by decide),
    Function.iterate_succ_apply, sd 17496 16342 8748 8171 t (by decide),
    Function.iterate_succ_apply, sm 8748 8171 26244 24512 t (by decide),
    Function.iterate_succ_apply, sd 26244 24512 13122 12256 t (by decide),
    Function.iterate_succ_apply, sd 13122 12256 6561 6128 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7889 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7889) < 8192 * t + 7889 := by
  refine ⟨21, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7889 24576 23666 t (by decide),
    Function.iterate_succ_apply, sd 24576 23666 12288 11833 t (by decide),
    Function.iterate_succ_apply, sm 12288 11833 36864 35498 t (by decide),
    Function.iterate_succ_apply, sd 36864 35498 18432 17749 t (by decide),
    Function.iterate_succ_apply, sm 18432 17749 55296 53246 t (by decide),
    Function.iterate_succ_apply, sd 55296 53246 27648 26623 t (by decide),
    Function.iterate_succ_apply, sm 27648 26623 82944 79868 t (by decide),
    Function.iterate_succ_apply, sd 82944 79868 41472 39934 t (by decide),
    Function.iterate_succ_apply, sd 41472 39934 20736 19967 t (by decide),
    Function.iterate_succ_apply, sm 20736 19967 62208 59900 t (by decide),
    Function.iterate_succ_apply, sd 62208 59900 31104 29950 t (by decide),
    Function.iterate_succ_apply, sd 31104 29950 15552 14975 t (by decide),
    Function.iterate_succ_apply, sm 15552 14975 46656 44924 t (by decide),
    Function.iterate_succ_apply, sd 46656 44924 23328 22462 t (by decide),
    Function.iterate_succ_apply, sd 23328 22462 11664 11231 t (by decide),
    Function.iterate_succ_apply, sm 11664 11231 34992 33692 t (by decide),
    Function.iterate_succ_apply, sd 34992 33692 17496 16846 t (by decide),
    Function.iterate_succ_apply, sd 17496 16846 8748 8423 t (by decide),
    Function.iterate_succ_apply, sm 8748 8423 26244 25268 t (by decide),
    Function.iterate_succ_apply, sd 26244 25268 13122 12634 t (by decide),
    Function.iterate_succ_apply, sd 13122 12634 6561 6317 t (by decide), Function.iterate_zero_apply]
  omega

lemma d7905 (t : ℕ) : ∃ k : ℕ, (tmap^[k]) (8192 * t + 7905) < 8192 * t + 7905 := by
  refine ⟨16, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 8192 7905 24576 23714 t (by decide),
    Function.iterate_succ_apply, sd 24576 23714 12288 11857 t (by decide),
    Function.iterate_succ_apply, sm 12288 11857 36864 35570 t (by decide),
    Function.iterate_succ_apply, sd 36864 35570 18432 17785 t (by decide),
    Function.iterate_succ_apply, sm 18432 17785 55296 53354 t (by decide),
    Function.iterate_succ_apply, sd 55296 53354 27648 26677 t (by decide),
    Function.iterate_succ_apply, sm 27648 26677 82944 80030 t (by decide),
    Function.iterate_succ_apply, sd 82944 80030 41472 40015 t (by decide),
    Function.iterate_succ_apply, sm 41472 40015 124416 120044 t (by decide),
    Function.iterate_succ_apply, sd 124416 120044 62208 60022 t (by decide),
    Function.iterate_succ_apply, sd 62208 60022 31104 30011 t (by decide),
    Function.iterate_succ_apply, sm 31104 30011 93312 90032 t (by decide),
    Function.iterate_succ_apply, sd 93312 90032 46656 45016 t (by decide),
    Function.iterate_succ_apply, sd 46656 45016 23328 22508 t (by decide),
    Function.iterate_succ_apply, sd 23328 22508 11664 11254 t (by decide),
    Function.iterate_succ_apply, sd 11664 11254 5832 5627 t (by decide), Function.iterate_zero_apply]
  omega

end OMA.Q4A081169

theorem OMA.solution : OMA.R_oeis_a081169_R1_H4_R1.H1 := by
  intro y _ _ _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show y = 8192 * (y / 8192) + 209 by omega]; exact OMA.Q4A081169.d209 _
  · rw [show y = 8192 * (y / 8192) + 225 by omega]; exact OMA.Q4A081169.d225 _
  · rw [show y = 8192 * (y / 8192) + 449 by omega]; exact OMA.Q4A081169.d449 _
  · rw [show y = 8192 * (y / 8192) + 737 by omega]; exact OMA.Q4A081169.d737 _
  · rw [show y = 8192 * (y / 8192) + 977 by omega]; exact OMA.Q4A081169.d977 _
  · rw [show y = 8192 * (y / 8192) + 1233 by omega]; exact OMA.Q4A081169.d1233 _
  · rw [show y = 8192 * (y / 8192) + 1473 by omega]; exact OMA.Q4A081169.d1473 _
  · rw [show y = 8192 * (y / 8192) + 1505 by omega]; exact OMA.Q4A081169.d1505 _
  · rw [show y = 8192 * (y / 8192) + 1509 by omega]; exact OMA.Q4A081169.d1509 _
  · rw [show y = 8192 * (y / 8192) + 1745 by omega]; exact OMA.Q4A081169.d1745 _
  · rw [show y = 8192 * (y / 8192) + 1761 by omega]; exact OMA.Q4A081169.d1761 _
  · rw [show y = 8192 * (y / 8192) + 2241 by omega]; exact OMA.Q4A081169.d2241 _
  · rw [show y = 8192 * (y / 8192) + 2257 by omega]; exact OMA.Q4A081169.d2257 _
  · rw [show y = 8192 * (y / 8192) + 2273 by omega]; exact OMA.Q4A081169.d2273 _
  · rw [show y = 8192 * (y / 8192) + 2497 by omega]; exact OMA.Q4A081169.d2497 _
  · rw [show y = 8192 * (y / 8192) + 2753 by omega]; exact OMA.Q4A081169.d2753 _
  · rw [show y = 8192 * (y / 8192) + 2785 by omega]; exact OMA.Q4A081169.d2785 _
  · rw [show y = 8192 * (y / 8192) + 3009 by omega]; exact OMA.Q4A081169.d3009 _
  · rw [show y = 8192 * (y / 8192) + 3265 by omega]; exact OMA.Q4A081169.d3265 _
  · rw [show y = 8192 * (y / 8192) + 3281 by omega]; exact OMA.Q4A081169.d3281 _
  · rw [show y = 8192 * (y / 8192) + 3521 by omega]; exact OMA.Q4A081169.d3521 _
  · rw [show y = 8192 * (y / 8192) + 3809 by omega]; exact OMA.Q4A081169.d3809 _
  · rw [show y = 8192 * (y / 8192) + 4033 by omega]; exact OMA.Q4A081169.d4033 _
  · rw [show y = 8192 * (y / 8192) + 4289 by omega]; exact OMA.Q4A081169.d4289 _
  · rw [show y = 8192 * (y / 8192) + 4305 by omega]; exact OMA.Q4A081169.d4305 _
  · rw [show y = 8192 * (y / 8192) + 4545 by omega]; exact OMA.Q4A081169.d4545 _
  · rw [show y = 8192 * (y / 8192) + 4833 by omega]; exact OMA.Q4A081169.d4833 _
  · rw [show y = 8192 * (y / 8192) + 5057 by omega]; exact OMA.Q4A081169.d5057 _
  · rw [show y = 8192 * (y / 8192) + 5073 by omega]; exact OMA.Q4A081169.d5073 _
  · rw [show y = 8192 * (y / 8192) + 5329 by omega]; exact OMA.Q4A081169.d5329 _
  · rw [show y = 8192 * (y / 8192) + 5569 by omega]; exact OMA.Q4A081169.d5569 _
  · rw [show y = 8192 * (y / 8192) + 5585 by omega]; exact OMA.Q4A081169.d5585 _
  · rw [show y = 8192 * (y / 8192) + 5601 by omega]; exact OMA.Q4A081169.d5601 _
  · rw [show y = 8192 * (y / 8192) + 5605 by omega]; exact OMA.Q4A081169.d5605 _
  · rw [show y = 8192 * (y / 8192) + 5841 by omega]; exact OMA.Q4A081169.d5841 _
  · rw [show y = 8192 * (y / 8192) + 5857 by omega]; exact OMA.Q4A081169.d5857 _
  · rw [show y = 8192 * (y / 8192) + 5861 by omega]; exact OMA.Q4A081169.d5861 _
  · rw [show y = 8192 * (y / 8192) + 6097 by omega]; exact OMA.Q4A081169.d6097 _
  · rw [show y = 8192 * (y / 8192) + 6113 by omega]; exact OMA.Q4A081169.d6113 _
  · rw [show y = 8192 * (y / 8192) + 6117 by omega]; exact OMA.Q4A081169.d6117 _
  · rw [show y = 8192 * (y / 8192) + 6337 by omega]; exact OMA.Q4A081169.d6337 _
  · rw [show y = 8192 * (y / 8192) + 6353 by omega]; exact OMA.Q4A081169.d6353 _
  · rw [show y = 8192 * (y / 8192) + 6369 by omega]; exact OMA.Q4A081169.d6369 _
  · rw [show y = 8192 * (y / 8192) + 6593 by omega]; exact OMA.Q4A081169.d6593 _
  · rw [show y = 8192 * (y / 8192) + 6625 by omega]; exact OMA.Q4A081169.d6625 _
  · rw [show y = 8192 * (y / 8192) + 6629 by omega]; exact OMA.Q4A081169.d6629 _
  · rw [show y = 8192 * (y / 8192) + 6865 by omega]; exact OMA.Q4A081169.d6865 _
  · rw [show y = 8192 * (y / 8192) + 6881 by omega]; exact OMA.Q4A081169.d6881 _
  · rw [show y = 8192 * (y / 8192) + 7105 by omega]; exact OMA.Q4A081169.d7105 _
  · rw [show y = 8192 * (y / 8192) + 7121 by omega]; exact OMA.Q4A081169.d7121 _
  · rw [show y = 8192 * (y / 8192) + 7377 by omega]; exact OMA.Q4A081169.d7377 _
  · rw [show y = 8192 * (y / 8192) + 7393 by omega]; exact OMA.Q4A081169.d7393 _
  · rw [show y = 8192 * (y / 8192) + 7617 by omega]; exact OMA.Q4A081169.d7617 _
  · rw [show y = 8192 * (y / 8192) + 7649 by omega]; exact OMA.Q4A081169.d7649 _
  · rw [show y = 8192 * (y / 8192) + 7653 by omega]; exact OMA.Q4A081169.d7653 _
  · rw [show y = 8192 * (y / 8192) + 7889 by omega]; exact OMA.Q4A081169.d7889 _
  · rw [show y = 8192 * (y / 8192) + 7905 by omega]; exact OMA.Q4A081169.d7905 _
