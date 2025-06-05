module TUIUtilityFunctions

open Spectre.Console

let makeYesNoPrompt s =
    let confirmation_prompt = TextPrompt<bool>(s)
    confirmation_prompt.AddChoice(true) |> ignore
    confirmation_prompt.AddChoice(false) |> ignore
    confirmation_prompt.DefaultValue(true) |> ignore
    confirmation_prompt.WithConverter(fun choice -> if choice then "y" else "n") |> ignore
    AnsiConsole.Prompt(confirmation_prompt)

let askWithBack (prompt: string) : string option =
    let input = AnsiConsole.Ask<string>($"{prompt} (or type 'back'):")
    if input.Trim().ToLower() = "back" then None else Some input
