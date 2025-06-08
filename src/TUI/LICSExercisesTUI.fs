module LICSExercisesTUI

open Spectre.Console
open TUIUtilityFunctions
open PrintLICSExercises

let runLICSExercisesTUI () =
    let mutable keepRunning = true
    let exercises = 
        [Exercise1_2_1_a , "1.2.1(a):" ; Exercise1_2_1_b , "1.2.1(b):" ; Exercise1_2_1_c , "1.2.1(c):" ; Exercise1_2_1_d , "1.2.1(d):" ; Exercise1_2_1_e , "1.2.1(e):" ; Exercise1_2_1_f , "1.2.1(f):" ; Exercise1_2_1_g , "1.2.1(g):" ; Exercise1_2_1_h , "1.2.1(h):" ; Exercise1_2_1_i , "1.2.1(i):" ; Exercise1_2_1_j , "1.2.1(j):" ; Exercise1_2_1_k , "1.2.1(k):" ; Exercise1_2_1_l , "1.2.1(l):" ; Exercise1_2_1_m , "1.2.1(m):" ; Exercise1_2_1_n , "1.2.1(n):" ; Exercise1_2_1_o , "1.2.1(o):" ; Exercise1_2_1_p , "1.2.1(p):" ; Exercise1_2_1_q , "1.2.1(q):" ; Exercise1_2_1_r , "1.2.1(r):" ; Exercise1_2_1_s , "1.2.1(s):" ; Exercise1_2_1_t , "1.2.1(t):" ; Exercise1_2_1_u , "1.2.1(u):" ; Exercise1_2_1_v , "1.2.1(v):" ; Exercise1_2_1_w , "1.2.1(w):" ; Exercise1_2_1_x , "1.2.1(x):" ; Exercise1_2_1_y , "1.2.1(y):";
         Exercise1_2_2_a , "1.2.2(a):" ; Exercise1_2_2_b , "1.2.2(b):" ; Exercise1_2_2_c , "1.2.2(c):" ; Exercise1_2_2_d , "1.2.2(d):" ; Exercise1_2_2_e , "1.2.2(e):" ; Exercise1_2_2_f , "1.2.2(f):" ; Exercise1_2_2_g , "1.2.2(g):" ; Exercise1_2_2_h , "1.2.2(h):" ; Exercise1_2_2_i , "1.2.2(i):" ; 
         Exercise1_2_3_a , "1.2.3(a):" ; Exercise1_2_3_b , "1.2.3(b):" ; Exercise1_2_3_c , "1.2.3(c):" ; Exercise1_2_3_d , "1.2.3(d):" ; Exercise1_2_3_e , "1.2.3(e):" ; Exercise1_2_3_f , "1.2.3(f):" ; Exercise1_2_3_g , "1.2.3(g):" ; Exercise1_2_3_h , "1.2.3(h):" ; Exercise1_2_3_i , "1.2.3(i):" ; Exercise1_2_3_j , "1.2.3(j):" ; Exercise1_2_3_k , "1.2.3(k):" ; Exercise1_2_3_l , "1.2.3(l):" ; Exercise1_2_3_m , "1.2.3(m):" ; Exercise1_2_3_n , "1.2.3(n):" ; Exercise1_2_3_o , "1.2.3(o):" ; Exercise1_2_3_p , "1.2.3(p):" ; Exercise1_2_3_q , "1.2.3(q):" ; Exercise1_2_3_r , "1.2.3(r):" ; Exercise1_2_3_s , "1.2.3(s):" ; Exercise1_2_3_t , "1.2.3(t):" ; Exercise1_2_3_u , "1.2.3(u):" ; Exercise1_2_3_v , "1.2.3(v):" ; 
         Exercise1_2_5_a , "1.2.5(a):" ; Exercise1_2_5_b , "1.2.5(b):" ; Exercise1_2_5_c , "1.2.5(c):" ; Exercise1_2_5_d , "1.2.5(d):" ; 
         Exercise1_4_1 , "1.4.1:"; 
         Exercise1_4_2_a , "1.4.2(a):"; Exercise1_4_2_b , "1.4.2(b):"; Exercise1_4_2_c , "1.4.2(c):"; Exercise1_4_2_d , "1.4.2(d):";Exercise1_4_2_e , "1.4.2(e):"; Exercise1_4_2_f , "1.4.2(f):"; Exercise1_4_2_g , "1.4.2(g):";Exercise1_4_2_h , "1.4.2(h):"; Exercise1_4_2_i , "1.4.2(i):"; 
         Exercise1_4_3_a , "1.4.3(a):"; Exercise1_4_3_b , "1.4.3(b):"; Exercise1_4_3_c, "1.4.3(c):";Exercise1_4_3_d , "1.4.3(d):";
         Exercise1_4_4_a , "1.4.4(a):";Exercise1_4_4_b , "1.4.4(b):"; 
         Exercise1_4_5 , "1.4.5:"; 
         Exercise1_4_12_a , "1.4.12(a):" ; Exercise1_4_12_b , "1.4.12(b):" ; Exercise1_4_12_c , "1.4.12(c):" ; Exercise1_4_12_d , "1.4.12(d):" ; Exercise1_4_12_e , "1.4.12(e):" ; 
         Exercise1_4_13_a , "1.4.13(a):" ; Exercise1_4_13_b , "1.4.13(b):" ; Exercise1_4_13_c , "1.4.13(c):" ;Exercise1_4_13_d , "1.4.13(d):" ; 
         Exercise1_4_16_a , "1.4.16(a):" ; Exercise1_4_16_b , "1.4.16(b):" ;Exercise1_4_16_c , "1.4.16(c):" ; Exercise1_4_16_d , "1.4.16(d):" ;Exercise1_4_16_e , "1.4.16(e):" ;Exercise1_4_16_f , "1.4.16(f):" ; Exercise1_4_16_g , "1.4.16(g):" ; Exercise1_4_16_h , "1.4.16(h):" ;Exercise1_4_16_i , "1.4.16(i):" ; Exercise1_4_16_j , "1.4.16(j):" ;Exercise1_4_16_k , "1.4.16(k):"; 
         Exercise1_4_17_a , "1.4.17(a):" ; Exercise1_4_17_b , "1.4.17(b):" ; 
         Exercise1_5_2_a , "1.5.2(a):" ; Exercise1_5_2_b , "1.5.2(b):" ; Exercise1_5_2_c , "1.5.2(c):" ; Exercise1_5_2_d ,"1.5.2(d):"; 
         Exercise1_5_9 , "1.5.9:"; 
         Exercise2_3_9_a ,"2.3.9(a):";Exercise2_3_9_b ,"2.3.9(b):"; Exercise2_3_9_c , "2.3.9(c):"; Exercise2_3_9_d , "2.3.9(d):"; Exercise2_3_9_g , "2.3.9(g):";Exercise2_3_9_j ,"2.3.9(j):"; Exercise2_3_9_p , "2.3.9(p):";Exercise2_3_9_q , "2.3.9(q):"; Exercise2_3_9_r ,"2.3.9(r):"; 
         Exercise2_3_10_a ,"2.3.10(a):"; Exercise2_3_10_b ,"2.3.10(b):";Exercise2_3_10_c,"2.3.10(c):";Exercise2_3_10_d,"2.3.10(d):"; 
         Exercise2_3_12, "2.3.12:"]
        |> List.map (fun (exercise, str) -> (str, exercise))
    let option_group_1 = 
        [Exercise1_2_1_a , "1.2.1(a):" ; Exercise1_2_1_b , "1.2.1(b):" ; Exercise1_2_1_c , "1.2.1(c):" ; Exercise1_2_1_d , "1.2.1(d):" ; Exercise1_2_1_e , "1.2.1(e):" ; Exercise1_2_1_f , "1.2.1(f):" ; Exercise1_2_1_g , "1.2.1(g):" ; Exercise1_2_1_h , "1.2.1(h):" ; Exercise1_2_1_i , "1.2.1(i):" ; Exercise1_2_1_j , "1.2.1(j):" ; Exercise1_2_1_k , "1.2.1(k):" ; Exercise1_2_1_l , "1.2.1(l):" ; Exercise1_2_1_m , "1.2.1(m):" ; Exercise1_2_1_n , "1.2.1(n):" ; Exercise1_2_1_o , "1.2.1(o):" ; Exercise1_2_1_p , "1.2.1(p):" ; Exercise1_2_1_q , "1.2.1(q):" ; Exercise1_2_1_r , "1.2.1(r):" ; Exercise1_2_1_s , "1.2.1(s):" ; Exercise1_2_1_t , "1.2.1(t):" ; Exercise1_2_1_u , "1.2.1(u):" ; Exercise1_2_1_v , "1.2.1(v):" ; Exercise1_2_1_w , "1.2.1(w):" ; Exercise1_2_1_x , "1.2.1(x):" ; Exercise1_2_1_y , "1.2.1(y):"]
        |> List.map snd |> Array.ofList
    let option_group_2 =
        [Exercise1_2_2_a , "1.2.2(a):" ; Exercise1_2_2_b , "1.2.2(b):" ; Exercise1_2_2_c , "1.2.2(c):" ; Exercise1_2_2_d , "1.2.2(d):" ; Exercise1_2_2_e , "1.2.2(e):" ; Exercise1_2_2_f , "1.2.2(f):" ; Exercise1_2_2_g , "1.2.2(g):" ; Exercise1_2_2_h , "1.2.2(h):" ; Exercise1_2_2_i , "1.2.2(i):"]
        |> List.map snd |> Array.ofList
    let option_group_3 =
        [Exercise1_2_3_a , "1.2.3(a):" ; Exercise1_2_3_b , "1.2.3(b):" ; Exercise1_2_3_c , "1.2.3(c):" ; Exercise1_2_3_d , "1.2.3(d):" ; Exercise1_2_3_e , "1.2.3(e):" ; Exercise1_2_3_f , "1.2.3(f):" ; Exercise1_2_3_g , "1.2.3(g):" ; Exercise1_2_3_h , "1.2.3(h):" ; Exercise1_2_3_i , "1.2.3(i):" ; Exercise1_2_3_j , "1.2.3(j):" ; Exercise1_2_3_k , "1.2.3(k):" ; Exercise1_2_3_l , "1.2.3(l):" ; Exercise1_2_3_m , "1.2.3(m):" ; Exercise1_2_3_n , "1.2.3(n):" ; Exercise1_2_3_o , "1.2.3(o):" ; Exercise1_2_3_p , "1.2.3(p):" ; Exercise1_2_3_q , "1.2.3(q):" ; Exercise1_2_3_r , "1.2.3(r):" ; Exercise1_2_3_s , "1.2.3(s):" ; Exercise1_2_3_t , "1.2.3(t):" ; Exercise1_2_3_u , "1.2.3(u):" ; Exercise1_2_3_v , "1.2.3(v):"]
        |> List.map snd |> Array.ofList
    let option_group_4 =
        [Exercise1_2_5_a , "1.2.5(a):" ; Exercise1_2_5_b , "1.2.5(b):" ; Exercise1_2_5_c , "1.2.5(c):" ; Exercise1_2_5_d , "1.2.5(d):"]
        |> List.map snd |> Array.ofList
    let choise_1 = "Exercise 1.4.1:"
    let option_group_5 =
        [Exercise1_4_2_a , "1.4.2(a):"; Exercise1_4_2_b , "1.4.2(b):"; Exercise1_4_2_c , "1.4.2(c):"; Exercise1_4_2_d , "1.4.2(d):";Exercise1_4_2_e , "1.4.2(e):"; Exercise1_4_2_f , "1.4.2(f):"; Exercise1_4_2_g , "1.4.2(g):";Exercise1_4_2_h , "1.4.2(h):"; Exercise1_4_2_i , "1.4.2(i):"]
        |> List.map snd |> Array.ofList
    let option_group_6 =
        [Exercise1_4_3_a , "1.4.3(a):"; Exercise1_4_3_b , "1.4.3(b):"; Exercise1_4_3_c, "1.4.3(c):";Exercise1_4_3_d , "1.4.3(d):"]
        |> List.map snd |> Array.ofList
    let option_group_7 =
        [Exercise1_4_4_a , "1.4.4(a):";Exercise1_4_4_b , "1.4.4(b):"]
        |> List.map snd |> Array.ofList
    let choise_2 = "Exercise 1.4.5:"
    let option_group_8 =
        [Exercise1_4_12_a , "1.4.12(a):" ; Exercise1_4_12_b , "1.4.12(b):" ; Exercise1_4_12_c , "1.4.12(c):" ; Exercise1_4_12_d , "1.4.12(d):" ; Exercise1_4_12_e , "1.4.12(e):"]
        |> List.map snd |> Array.ofList
    let option_group_9 =
        [Exercise1_4_13_a , "1.4.13(a):" ; Exercise1_4_13_b , "1.4.13(b):" ; Exercise1_4_13_c , "1.4.13(c):" ;Exercise1_4_13_d , "1.4.13(d):"]
        |> List.map snd |> Array.ofList
    let option_group_10 =
        [Exercise1_4_16_a , "1.4.16(a):" ; Exercise1_4_16_b , "1.4.16(b):" ;Exercise1_4_16_c , "1.4.16(c):" ; Exercise1_4_16_d , "1.4.16(d):" ;Exercise1_4_16_e , "1.4.16(e):" ;Exercise1_4_16_f , "1.4.16(f):" ; Exercise1_4_16_g , "1.4.16(g):" ; Exercise1_4_16_h , "1.4.16(h):" ;Exercise1_4_16_i , "1.4.16(i):" ; Exercise1_4_16_j , "1.4.16(j):" ;Exercise1_4_16_k , "1.4.16(k):"]
        |> List.map snd |> Array.ofList
    let option_group_11 =
        [Exercise1_4_17_a , "1.4.17(a):" ; Exercise1_4_17_b , "1.4.17(b):"]
        |> List.map snd |> Array.ofList
    let option_group_12 =
        [Exercise1_5_2_a , "1.5.2(a):" ; Exercise1_5_2_b , "1.5.2(b):" ; Exercise1_5_2_c , "1.5.2(c):" ; Exercise1_5_2_d ,"1.5.2(d):"]
        |> List.map snd |> Array.ofList
    let choise_3 = "Exercise 1.5.9:"
    let option_group_13 =
        [Exercise2_3_9_a ,"2.3.9(a):";Exercise2_3_9_b ,"2.3.9(b):"; Exercise2_3_9_c , "2.3.9(c):"; Exercise2_3_9_d , "2.3.9(d):"; Exercise2_3_9_g , "2.3.9(g):";Exercise2_3_9_j ,"2.3.9(j):"; Exercise2_3_9_p , "2.3.9(p):";Exercise2_3_9_q , "2.3.9(q):"; Exercise2_3_9_r ,"2.3.9(r):"]
        |> List.map snd |> Array.ofList
    let option_group_14 =
        [Exercise2_3_10_a ,"2.3.10(a):"; Exercise2_3_10_b ,"2.3.10(b):";Exercise2_3_10_c,"2.3.10(c):";Exercise2_3_10_d,"2.3.10(d):"]
        |> List.map snd |> Array.ofList
    let choise_4 = "Exercise 2.3.12:"
    let exercise_map = exercises |> Map.ofList
    while keepRunning do
        let multi_prompt = MultiSelectionPrompt<string>()
        multi_prompt.Title <- "What LICS exercises should we generate solutions for?"
        multi_prompt.AddChoiceGroup ("Exercises 1.2.1", option_group_1) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.2.2", option_group_2) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.2.3", option_group_3) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.2.5", option_group_4) |> ignore
        multi_prompt.AddChoice choise_1 |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.2", option_group_5) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.3", option_group_6) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.4", option_group_7) |> ignore
        multi_prompt.AddChoice choise_2 |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.12", option_group_8) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.13", option_group_9) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.16", option_group_10) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.4.17", option_group_11) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 1.5.2", option_group_12) |> ignore
        multi_prompt.AddChoice choise_3 |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 2.3.9", option_group_13) |> ignore
        multi_prompt.AddChoiceGroup ("Exercises 2.3.10", option_group_14) |> ignore
        multi_prompt.AddChoice choise_4 |> ignore
        multi_prompt.PageSize <- 20
        let choises = AnsiConsole.Prompt(multi_prompt)
        for choise in choises do
            match Map.tryFind choise exercise_map with
            | Some exercise -> exercise()
            | None -> ()
        if not (makeYesNoPrompt "Want to solve more exercises?") then
            keepRunning <- false
    ()
